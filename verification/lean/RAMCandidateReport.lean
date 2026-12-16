import RAMCandidateTable
import RAMCandidateOffsets

/-!
# Checking candidate offsets and concatenating reports

The comparison and the two extensions are guarded by the distance and
window checks. A bounded flat map unrolls two trial offsets at an anchor.
No data outside the current cell are retained.
-/

namespace Leftmost.RAM.Candidate

open PrimitiveOps Window

variable {I : Type} {C : Ctx I} {l r F L s h lo hi d : I → Nat}

private def filterReport {v p : I → Nat}
    (base : Num C F) (scale : Num C L) (dist : Num C d) (prev : Num C p) (stop : Num C v) :
    Can C (fun i => if F i ≤ v i ∧ v i < F i + L i ∧ p i + d i ≤ v i then
      [d i, v i] else []) := by
  -- The same right endpoint occurs in every test and in the output.
  apply stop.save
  intro D last old
  have keep := ((old base).le last).and
    ((last.lt (old (base.add scale))).and (((old prev).add (old dist)).le last))
  exact Can.ite keep (((old dist).cons last).on _) (Can.nil _)

private def report_words (left : LeftEndImpl) (right : RightEndImpl) (test : TestSameImpl)
    (low : Num C l) (high : Num C r) (base : Num C F) (scale : Num C L)
    (start : Num C s) (width : Num C h) (lower : Num C lo) (upper : Num C hi) (gap : Num C d)
    (ok : ∀ i, C.ok i → l i ≤ s i ∧ s i + h i ≤ r i ∧ r i ≤ (C.a i).n)
    (pay : Pay C (fun i => r i - l i + h i)) :
    Can C (fun i => pairs (report (C.a i).w (l i) (r i) (F i) (L i) (s i) (h i)
      (lo i) (hi i) (d i))) := by
  let ready i := lo i ≤ d i ∧ d i < hi i ∧ s i + d i + h i ≤ r i
  have check : Test C ready :=
    (lower.le gap).and ((gap.lt upper).and (((start.add gap).add width).le high))
  apply Can.branch check
  · have range (i) (hi' : (C.on ready).ok i) : l i ≤ s i ∧ s i + d i + h i ≤ r i ∧
        r i ≤ ((C.on ready).a i).n := ⟨(ok i hi'.1).1, hi'.2.2.2, (ok i hi'.1).2.2⟩
    have fee := pay.on ready
    have same : Test (C.on ready) (fun i => testSame (C.a i).w (s i) (s i + d i) (h i) = true) :=
      Impl.call test (fun i => (s i, s i + d i, h i))
        ((start.cons ((start.add gap).cons width)).on ready)
        (by intro i hi'; have := range i hi'; dsimp only; omega)
        (fee.down (by intro i _; dsimp only; omega))
    have prev := leftNum left (low.on ready) (start.on ready) (gap.on ready)
      (by intro i hi'; have := range i hi'; omega)
      (fee.down (by intro i hi'; have := range i hi'; omega))
    have stop := rightNum right (high.on ready) (((start.add gap).add width).on ready)
      (gap.on ready) (by intro i hi'; have := range i hi'; omega)
      (fee.down (by intro i hi'; have := range i hi'; omega))
    have dist := gap.on ready
    have accepted := filterReport (base.on ready) (scale.on ready) dist prev (stop.sub dist)
    apply Can.congr (Can.ite same (accepted.on _) (Can.nil _))
    intro i hi'
    obtain ⟨a, b, c⟩ := hi'.2
    by_cases eq : Same (C.a i).w (s i) (s i + d i) (h i)
    · simp only [report, a, b, c, testSame_spec, eq, true_and, ↓reduceIte, Ctx.on]
      split <;> rename_i hit <;> simp [hit, pairs]
    · simp [report, testSame_spec, eq, pairs]
  · apply (Can.nil _).congr
    intro i hi'
    have miss : ¬ready i := hi'.2
    unfold ready at miss
    unfold report
    rw [ite_eq_right (fun a => miss ⟨a.1, a.2.1, a.2.2.1⟩)]
    rfl

private theorem append (a b : List (Nat × Nat)) : pairs (a ++ b) = pairs a ++ pairs b :=
  List.flatMap_append

private def expand {v : I → List Nat} {m : Nat}
    (f : I → Nat → List (Nat × Nat))
    (body : ∀ d, Num C d → Can C (fun i => pairs (f i (d i))))
    (data : Can C v) (len : ∀ i, C.ok i → (v i).length ≤ m) :
    Can C (fun i => pairs ((v i).flatMap (f i))) := by
  induction m generalizing v with
  | zero =>
    apply (Can.nil _).congr
    intro i hi
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (len i hi))]
    rfl
  | succ m ih =>
    have rest := ih (data.drop 1) (by
      intro i hi; rw [List.length_drop]; have := len i hi; omega)
    have all := (body _ (data.get 0)).append rest
    apply Can.congr (Can.ite (present data) (all.on _) (Can.nil _))
    intro i _
    cases v i <;> simp only [List.flatMap_cons, append, ne_eq, List.cons_ne_nil,
      not_false_eq_true, ↓reduceIte, not_true_eq_false] <;> rfl

/-- At width one the only possible trial distance is `lo`. Testing
it with the usual report guard already checks both the range and the
letter equality, so an additional matching search is unnecessary. -/
private theorem single_trial (w : Nat → Nat) (l r F L s lo hi : Nat) (hw : hi ≤ lo + 1) :
    [lo].flatMap (report w l r F L s 1 lo hi) =
      (offsets w l r s 1 lo hi).flatMap (report w l r F L s 1 lo hi) := by
  have valid := summarize_spec w s 1 (s+lo) (min (s+hi) (r+1-1))
  unfold offsets
  generalize summarize w s 1 (s+lo) (min (s+hi) (r+1-1)) = m at valid ⊢
  cases m with
  | empty =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold report
    split
    · rename_i yes
      exact (valid (s+lo) ⟨Nat.le_refl _, by omega, yes.2.2.2⟩).elim
    · rfl
  | single x =>
    have fromLeft := valid.1.1
    have toRight := valid.1.2.1
    dsimp only
    rw [show x - s = lo by omega]
  | many x y z =>
    obtain ⟨pos, small, _⟩ := short_window valid (by omega)
    omega

private def trials (w : Nat → Nat) (l r s h lo hi : Nat) :=
  if h = 1 then [lo] else offsets w l r s h lo hi

private theorem trials_length (w : Nat → Nat) (l r s h lo hi : Nat) :
    (trials w l r s h lo hi).length ≤ 2 := by
  unfold trials
  split
  · exact Nat.le_succ 1
  · exact offsets_length ..

def anchor_words (gs : ProbeImpl) (left : LeftEndImpl) (right : RightEndImpl)
    (test : TestSameImpl)
    (low : Num C l) (high : Num C r) (base : Num C F) (scale : Num C L)
    (start : Num C s) (width : Num C h) (lower : Num C lo) (upper : Num C hi)
    (ok : ∀ i, C.ok i → l i ≤ s i ∧ r i ≤ (C.a i).n ∧
      lo i ≤ 8 * (C.a i).n ∧ hi i ≤ lo i + h i)
    (pay : Pay C (fun i => r i - l i + h i))
    (short : Pay C (fun i => if h i = 1 then 0 else 3 * h i + 1) :=
      (((pay.add pay).add pay).add (Pay.lit C 1)).down (by intro i _; split <;> omega)) :
    Can C (fun i => pairs (anchor (C.a i).w (l i) (r i) (F i) (L i) (s i) (h i)
      (lo i) (hi i))) := by
  let active i := s i + h i ≤ r i
  apply Can.branch ((start.add width).le high)
  · have fee := pay.on active
    let long i := ¬h i = 1
    have data : Can (C.on active)
        (fun i => trials (C.a i).w (l i) (r i) (s i) (h i) (lo i) (hi i)) := by
      unfold trials
      apply Can.ite ((width.eq (Num.lit C 1)).on active) ((lower.on active).on _)
      apply offset_words gs left right ((low.on active).on long) ((high.on active).on long)
        ((start.on active).on long) ((width.on active).on long) ((lower.on active).on long)
        ((upper.on active).on long) _ (fee.on long)
        (((short.on active).on long).down (fun _ hi' => by
          rw [ite_eq_right hi'.2]
          exact Nat.le_refl _))
      exact fun i h => ⟨(ok i h.1.1).1, h.1.2, (ok i h.1.1).2⟩
    -- The eight report arguments have fixed width. Keep the variable-length
    -- offset sequence after them so both trials share one matcher result.
    have window := (low.cons high).append (base.cons scale)
    have query := (start.cons width).append (lower.cons upper)
    have saved := ((window.append query).on active).append data
    let D := (C.on active).replace saved
    apply saved.follow
    have offsetsData : Can D (fun i =>
        trials (C.a i).w (l i) (r i) (s i) (h i) (lo i) (hi i)) := (Can.input D).drop 8
    have block := expand (C := D)
      (fun i => report (C.a i).w (l i) (r i) (F i) (L i) (s i) (h i) (lo i) (hi i))
      (fun _ gap => report_words (C := D) (l := l) (r := r) (F := F) (L := L) (s := s)
        (h := h) (lo := lo) (hi := hi) left right test
        (Num.reg D 0 (fun _ => rfl)) (Num.reg D 1 (fun _ => rfl))
        (Num.reg D 2 (fun _ => rfl)) (Num.reg D 3 (fun _ => rfl))
        (Num.reg D 4 (fun _ => rfl)) (Num.reg D 5 (fun _ => rfl))
        (Num.reg D 6 (fun _ => rfl)) (Num.reg D 7 (fun _ => rfl)) gap
        (fun i hi' => ⟨(ok i hi'.1).1, hi'.2, (ok i hi'.1).2.1⟩) fee)
      offsetsData (fun _ _ => trials_length ..)
    apply block.congr
    intro i hi'
    rw [anchor, ite_eq_left hi'.2]
    unfold trials
    split
    · rename_i unit
      have hw := (ok i hi'.1).2.2.2
      rw [unit] at hw ⊢
      rw [single_trial _ _ _ _ _ _ _ _ hw]
    · rfl
  · apply (Can.nil _).congr
    intro _ hi'
    rw [anchor, ite_eq_right hi'.2]
    rfl

def grid (f : I → Nat → List (Nat × Nat))
    (body : ∀ j, Can C (fun i => pairs (f i j))) (js : List Nat) :
    Can C (fun i => pairs (js.flatMap (f i))) := by
  cases js with
  | nil => exact Can.nil _
  | cons j js =>
    apply ((body j).append (grid f body js)).congr
    intro i _
    rw [List.flatMap_cons, append]

end Leftmost.RAM.Candidate
