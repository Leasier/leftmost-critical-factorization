import Probe

/-!
# Block maximum (Appendix B, Lemma B.1)

In the multiple-occurrence case the common periodic prefix length
`min A (E-x)` is nonincreasing in the start `x`. Thus its maximum is
attained at the first hit. A longer match can occur only at `x = E-A`.
Testing that start by Lemma 5.2 avoids even the final pass over the
progression. The cap on the occurrence side never counts as a mismatch.
-/

namespace Leftmost.PrimitiveOps

open Window

universe u
variable {α : Type u} {w : Nat → α}
variable {n a b x y z t L H g A E k : Nat}

def Matched (w : Nat → α) (n x k : Nat) : Prop :=
  x + k ≤ n ∧ ∀ i, i < k → w i = w (x + i)

theorem Matched.prefix (h : Matched w n x k) (ht : t ≤ k) :
    Matched w n x t :=
  ⟨Nat.le_trans (Nat.add_le_add_left ht x) h.1, fun i hi => h.2 i (Nat.lt_of_lt_of_le hi ht)⟩

theorem hit_iff (hL : L ≤ n) :
    Hit w 0 L a (min b (n + 1 - L)) x ↔ a ≤ x ∧ x < b ∧ Matched w n x L := by
  simp only [Hit, Same, Matched, Nat.zero_add]
  constructor
  · rintro ⟨u, v, m⟩
    exact ⟨u, by omega, by omega, m⟩
  · rintro ⟨u, v, m, e⟩
    exact ⟨u, by omega, e⟩

/-- Either return zero or exhibit a hit attaining the answer. Every eligible
matched length in `[L, min (2*L) n]` is bounded above by it. -/
def BlockSpec (w : Nat → α) (n a b L v : Nat) : Prop :=
  (v = 0 ∨ ∃ x, a ≤ x ∧ x < b ∧ L ≤ v ∧ v ≤ min (2 * L) n ∧ Matched w n x v) ∧
  ∀ x k, a ≤ x → x < b → L ≤ k → k ≤ min (2 * L) n → Matched w n x k → k ≤ v

variable [DecidableEq α]

def direct (w : Nat → α) (n x H : Nat) : Timed Nat :=
  let cap := min H (n - x)
  ⟨seek (fun i => w i ≠ w (x + i)) 0 cap, cap + 1⟩

private theorem direct_spec (w : Nat → α) (H : Nat) (hx : x ≤ n) :
    let v := (direct w n x H).value
    v ≤ H ∧ Matched w n x v ∧ ∀ k, k ≤ H → Matched w n x k → k ≤ v := by
  unfold direct
  dsimp only
  have f := seek_spec (fun i => w i ≠ w (x + i)) 0 (min H (n - x))
  refine ⟨by omega, ⟨by omega, fun i hi =>
    Classical.byContradiction (f.2.2.2 _ (Nat.zero_le i) hi)⟩, ?_⟩
  rintro k hk ⟨bound, eq⟩
  apply Nat.le_of_not_gt
  intro h
  exact f.2.2.1 (by omega) (eq _ h)

private theorem direct_work (w : Nat → α) (n x H : Nat) : (direct w n x H).work ≤ H + 1 := by
  unfold direct
  dsimp only
  omega

omit [DecidableEq α] in
/-- Two periodic templates that agree on the anchor agree up to the
earlier exit. -/
private theorem common (init : Matched w n x L) (hg : 0 < g) (hgl : g < L)
    (he : E ≤ n) (left : Run w 0 (A - g) g) (right : Run w x (E - g) g) :
    Matched w n x (min A (E - x)) := by
  have := init.1
  refine ⟨by omega, ?_⟩
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < L
    · exact init.2 i small
    have e := left (i - g) (Nat.zero_le _) (by omega)
    have f := right (x + (i - g)) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [Nat.add_assoc, Nat.sub_add_cancel (by omega)] at f
    exact e.symm.trans ((ih _ (by omega) (by omega)).trans f)

omit [DecidableEq α] in
/-- A match outliving the shorter template must cross both boundaries
simultaneously. When the right boundary is before `x+k`, it is strictly
before both `n` and `z+H`. -/
private theorem exceptional (m : Matched w n x k) (hk : k ≤ H) (hx : x ≤ z)
    (hgA : g ≤ A) (hgE : z + g ≤ E)
    (left : Run w 0 (A - g) g) (right : Run w x (E - g) g)
    (lf : A < H → w (A - g) ≠ w A)
    (rf : E < min n (z + H) → w (E - g) ≠ w E)
    (past : min A (E - x) < k) : A < H ∧ E = x + A := by
  have bound := m.1
  rcases Nat.lt_trichotomy (x + A) E with l | e | r
  · apply False.elim
    apply lf (by omega)
    rw [m.2 (A - g) (by omega), m.2 A (by omega)]
    have step := right (x + (A - g)) (by omega) (by omega)
    rwa [Nat.add_assoc, Nat.sub_add_cancel hgA] at step
  · exact ⟨by omega, e.symm⟩
  · apply False.elim
    apply rf (by omega)
    have step := left (E - x - g) (Nat.zero_le _) (by omega)
    rw [Nat.sub_add_cancel (by omega), m.2 (E - x - g) (by omega),
        m.2 (E - x) (by omega), show x + (E - x - g) = E - g by omega,
        Nat.add_sub_of_le (by omega)] at step
    exact step

/-- The periodicity calculation on the pattern and the occurrence union. -/
private structure Extensions (w : Nat → α) (n L H x z g A E : Nat) : Prop where
  positive : 0 < g
  short : g < L
  al : L ≤ A
  ah : A ≤ H
  el : z + L ≤ E
  en : E ≤ n
  left : Run w 0 (A - g) g
  right : Run w x (E - g) g
  lf : A < H → w (A - g) ≠ w A
  rf : E < min n (z + H) → w (E - g) ≠ w E

private theorem extensions (hL : L ≤ n) (hh : L ≤ H) (hw : b ≤ a + L)
    (s : Span w 0 L a (min b (n + 1 - L)) x y z) :
    Extensions w n L H x z (y - x) (rightEnd w H L (y - x))
      (rightEnd w (min n (z + H)) (z + L) (y - x)) := by
  have width : min b (n + 1 - L) ≤ a + L := by omega
  obtain ⟨hg, hgl, _⟩ := short_window s width
  obtain ⟨p₀, p₁⟩ := s.periods width
  rw [Nat.zero_add] at p₀
  have zbound := ((hit_iff hL).mp s.last).2.2.1
  obtain ⟨al, ah, ap, af⟩ := rightEnd_spec w (by omega : y - x ≤ L) hh
  obtain ⟨el, eh, ep, ef⟩ := rightEnd_spec w (by omega : y - x ≤ z + L)
    (by omega : z + L ≤ min n (z + H))
  refine ⟨hg, hgl, al, ah, el, by omega, ?_, ?_, af, ef⟩
  · intro i il ir
    by_cases hi : i < L - (y - x)
    · exact p₀ _ il hi
    · exact ap _ (by omega) ir
  · intro i il ir
    by_cases hi : i < z + L - (y - x)
    · exact p₁ _ il hi
    · exact ep _ (by omega) ir

/-- The sole direct comparison in the multiple-hit branch is at `E - A`. -/
private def finish (w : Nat → α) (n H x A E : Nat) (s : Summary) : Timed Nat :=
  let base := min A (E - x)
  if A < H ∧ contains s (E - A) = true then
    let hit := direct w n (E - A) H
    ⟨max base hit.value, hit.work + 1⟩
  else ⟨base, 1⟩

private theorem finish_spec (hL : L ≤ n) (hw : b ≤ a + L)
    (s : Span w 0 L a (min b (n + 1 - L)) x y z)
    (ext : Extensions w n L (min (2 * L) n) x z (y - x) A E) :
    BlockSpec w n a b L (finish w n (min (2 * L) n) x A E (.many x y z)).value := by
  have width : min b (n + 1 - L) ≤ a + L := by omega
  have test (i : Nat) :=
    (contains_spec (s := .many x y z) s width i).trans (hit_iff hL)
  obtain ⟨hg, hgl, al, ah, el, en, left, right, lf, rf⟩ := ext
  have hfirst := (hit_iff hL).mp s.first
  have xz := s.greatest _ s.first
  have good := common hfirst.2.2 hg hgl en left right
  have base : L ≤ min A (E - x) := by omega
  have baseHi : min A (E - x) ≤ min (2 * L) n := by omega
  have past (t k : Nat) (ha : a ≤ t) (hb : t < b) (hl : L ≤ k)
      (hh : k ≤ min (2 * L) n) (m : Matched w n t k) (more : min A (E - x) < k) :
      A < min (2 * L) n ∧ contains (.many x y z) (E - A) = true ∧ E - A = t := by
    have ht := (hit_iff hL).mpr ⟨ha, hb, m.prefix hl⟩
    have low := s.least t ht
    have high := s.greatest t ht
    obtain ⟨hlt, e⟩ := exceptional m hh high (by omega) (by omega) left
      (fun i il ir => right i (by omega) ir) lf rf (by omega)
    have et : E - A = t := by omega
    exact ⟨hlt, et.symm ▸ (test t).mpr ⟨ha, hb, m.prefix hl⟩, et⟩
  unfold finish
  dsimp only
  split
  · rename_i found
    obtain ⟨ta, tb, init⟩ := (test _).mp found.2
    have := init.1
    obtain ⟨hi, mt, maxhit⟩ := direct_spec w (min (2 * L) n) (by omega : E - A ≤ n)
    have lt := maxhit L (by omega) init
    constructor
    · right
      dsimp only
      rcases Nat.le_total (min A (E - x)) (direct w n (E - A) (min (2 * L) n)).value with h | h
      · rw [Nat.max_eq_right h]
        exact ⟨_, ta, tb, lt, hi, mt⟩
      · rw [Nat.max_eq_left h]
        exact ⟨x, hfirst.1, hfirst.2.1, base, baseHi, good⟩
    · intro t k ha hb hl hh m
      dsimp only
      by_cases small : k ≤ min A (E - x)
      · omega
      have e := (past t k ha hb hl hh m (by omega)).2.2
      rw [← e] at m
      have := maxhit k hh m
      omega
  · rename_i miss
    refine ⟨.inr ⟨x, hfirst.1, hfirst.2.1, base, baseHi, good⟩, ?_⟩
    intro t k ha hb hl hh m
    apply Nat.le_of_not_gt
    intro more
    have e := past t k ha hb hl hh m more
    exact miss ⟨e.1, e.2.1⟩

private def process (w : Nat → α) (n L H : Nat) : Summary → Timed Nat
  | .empty => ⟨0, 1⟩
  | .single x =>
    let hit := direct w n x H
    ⟨hit.value, hit.work + 1⟩
  | .many x y z =>
    let g := y - x
    let A := rightEnd w H L g
    let E := rightEnd w (min n (z + H)) (z + L) g
    let ans := finish w n H x A E (.many x y z)
    ⟨ans.value, ans.work + (H - L) + (min n (z + H) - (z + L)) + 2⟩

private theorem process_spec (hL : L ≤ n) (hw : b ≤ a + L) {s : Summary}
    (hs : Valid w 0 L a (min b (n + 1 - L)) s) :
    BlockSpec w n a b L (process w n L (min (2 * L) n) s).value := by
  cases s with
  | empty =>
    refine ⟨.inl rfl, ?_⟩
    intro t k ha hb hl _ m
    exact False.elim (hs t ((hit_iff hL).mpr ⟨ha, hb, m.prefix hl⟩))
  | single x =>
    obtain ⟨xa, xb, init⟩ := (hit_iff hL).mp hs.1
    have := init.1
    obtain ⟨hi, mt, maxhit⟩ := direct_spec w (min (2 * L) n) (by omega : x ≤ n)
    have lt := maxhit L (by omega) init
    refine ⟨.inr ⟨x, xa, xb, lt, hi, mt⟩, ?_⟩
    intro t k ha hb hl hh m
    have e := hs.2 t ((hit_iff hL).mpr ⟨ha, hb, m.prefix hl⟩)
    subst t
    exact maxhit k hh m
  | many x y z =>
    exact finish_spec hL hw hs (extensions hL (by omega) hw hs)

private theorem process_work (w : Nat → α) (n : Nat) (hl : 0 < L)
    (hh : H ≤ 2 * L) (s : Summary) :
    (process w n L H s).work ≤ 8 * L := by
  cases s with
  | empty => simp only [process]; omega
  | single x =>
    simp only [process]
    have := direct_work w n x H
    omega
  | many x y z =>
    have bound (A E : Nat) : (finish w n H x A E (.many x y z)).work ≤ H + 2 := by
      have := direct_work w n (E - A) H
      unfold finish
      dsimp only
      split <;> dsimp only <;> omega
    let A := rightEnd w H L (y - x)
    let E := rightEnd w (min n (z + H)) (z + L) (y - x)
    have step := bound A E
    unfold A E at step
    simp only [process]
    omega

/-- The truncated maximum over starts `a ≤ x < b`, reported as zero
if no match reaches the scale. -/
def blockMax (w : Nat → α) (n a b L : Nat) : Timed Nat :=
  let stream := probe w 0 L a (min b (n + 1 - L))
  let answer := process w n L (min (2 * L) n) stream.value
  ⟨answer.value, stream.work + answer.work⟩

theorem blockMax_spec (w : Nat → α) (hL : L ≤ n) (hw : b ≤ a + L) :
    BlockSpec w n a b L (blockMax w n a b L).value :=
  process_spec hL hw (probe_spec w 0 L a (min b (n + 1 - L)))

theorem blockMax_work (w : Nat → α) (n : Nat) (hl : 0 < L) (hw : b ≤ a + L) :
    (blockMax w n a b L).work ≤ 12 * L := by
  have h := process_work w n hl (Nat.min_le_left (2 * L) n)
    (probe w 0 L a (min b (n + 1 - L))).value
  have := probe_work w 0 L a (min b (n + 1 - L))
  simp only [blockMax]
  omega

end Leftmost.PrimitiveOps
