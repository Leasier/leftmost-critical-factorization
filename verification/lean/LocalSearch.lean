import PeriodSearch

/-!
# Local-period query (Appendix C)

The four distance classes use a two-stream intersection, two one-sided
matching windows, and the already computed global period. Each one-sided
class is restricted to the current dyadic scale, even if its pattern is
much shorter than the width of that scale.
-/

namespace Leftmost.PrimitiveOps

open Window

universe u
variable {α : Type u} {w : Nat → α}
variable {n c d p L H u v : Nat}

/-- All comparisons at a cut whose two halves are complete. -/
theorem internal_iff (hd : 0 < d) (hl : d ≤ c) (hr : c + d ≤ n) :
    Local w n c d ↔ Same w (c - d) c d := by
  constructor
  · intro h i hi
    have e := h.2 (c - d + i) (by omega) (by omega) (by omega)
    rwa [show c - d + i + d = c + i by omega] at e
  · intro h
    refine ⟨hd, ?_⟩
    intro i il ir _
    have e := h (i - (c - d)) (by omega)
    rwa [show c - d + (i - (c - d)) = i by omega,
         show c + (i - (c - d)) = i + d by omega] at e

theorem left_iff (hl : c < d) (hr : c + d ≤ n) :
    Local w n c d ↔ Same w 0 d c := by
  constructor
  · intro h i hi
    rw [Nat.zero_add, Nat.add_comm d i]
    exact h.2 i (by omega) hi (by omega)
  · intro h
    refine ⟨by omega, ?_⟩
    intro i _ hi _
    have e := h i hi
    rwa [Nat.zero_add, Nat.add_comm d i] at e

theorem right_iff (hl : d ≤ c) (hr : n < c + d) (hc : c ≤ n) :
    Local w n c d ↔ Same w c (c - d) (n - c) := by
  constructor
  · intro h i hi
    have e := h.2 (c - d + i) (by omega) (by omega) (by omega)
    rw [show c - d + i + d = c + i by omega] at e
    exact e.symm
  · intro h
    refine ⟨by omega, ?_⟩
    intro i il ir hi
    have e := h (i - (c - d)) (by omega)
    rw [show c - d + (i - (c - d)) = i by omega,
        show c + (i - (c - d)) = i + d by omega] at e
    exact e.symm

theorem both_iff (hl : c < d) (hr : n < c + d) (hd : d ≤ n) :
    Local w n c d ↔ Period w n d :=
  ⟨fun h => ⟨h.1, hd, fun i hi => h.2 i (by omega) (by omega) hi⟩,
   fun h => h.localAt c⟩

/-- A missed query returns `n+1`. -/
private def Best (P : Nat → Prop) (n v : Nat) : Prop :=
  (v = n + 1 ∨ P v) ∧ ∀ d, P d → v ≤ d

private theorem Best.union {P Q : Nat → Prop} (a : Best P n u) (b : Best Q n v) :
    Best (fun i => P i ∨ Q i) n (min u v) := by
  constructor
  · rcases Nat.le_total u v with le | le
    · rw [Nat.min_eq_left le]
      exact a.1.imp id Or.inl
    · rw [Nat.min_eq_right le]
      exact b.1.imp id Or.inr
  · rintro i (hi | hi)
    · exact Nat.le_trans (Nat.min_le_left _ _) (a.2 i hi)
    · exact Nat.le_trans (Nat.min_le_right _ _) (b.2 i hi)

private def AtScale (w : Nat → α) (n c L H d : Nat) : Prop :=
  L ≤ d ∧ d ≤ H ∧ Local w n c d

variable [DecidableEq α]

/-- General first successful probe on a closed interval, possibly empty. -/
private def first (f : Nat → Bool) (L H n : Nat) : Nat :=
  let v := seek (fun i => f i = true) L (H + 1 - L)
  if v ≤ H then v else n + 1

private theorem first_spec (f : Nat → Bool) (P : Nat → Prop)
    (ok : ∀ d, L ≤ d → d ≤ H → (f d = true ↔ P d)) :
    Best (fun i => L ≤ i ∧ i ≤ H ∧ P i) n (first f L H n) := by
  let v := seek (fun i => f i = true) L (H + 1 - L)
  have hs := seek_spec (fun i => f i = true) L (H + 1 - L)
  have prev (d : Nat) (hl : L ≤ d) (hr : d ≤ H) (hit : P d) : v ≤ d :=
    seek_le _ _ hl ((ok _ hl hr).mpr hit)
  change Best _ _ (if v ≤ H then v else n + 1)
  split
  · rename_i h
    exact ⟨.inr ⟨hs.1, h, (ok _ hs.1 h).mp (hs.2.2.1 (by omega))⟩,
      fun _ hd => prev _ hd.1 hd.2.1 hd.2.2⟩
  · refine ⟨.inl rfl, ?_⟩
    rintro d ⟨hl, hr, hit⟩
    have := prev _ hl hr hit
    omega

private def internalQuery (w : Nat → α) (n c L H : Nat) : Timed Nat :=
  let u := min H (min c (n - c))
  let s := twoStream w c c L u
  ⟨first s.value L u n, s.work + (u + 1 - L)⟩

private theorem internal_spec (hl : 0 < L) (h2 : H < 2 * L) :
    Best (fun d => AtScale w n c L H d ∧ d ≤ c ∧ c + d ≤ n) n
      (internalQuery w n c L H).value := by
  let u := min H (min c (n - c))
  have h := first_spec (n := n) (L := L) (H := u) (twoStream w c c L u).value
    (Local w n c) (fun d lo hi =>
      (twoStream_spec (by omega) (by omega) lo hi).trans
        ((internal_iff (by omega) (by omega) (by omega)).symm))
  change Best _ _ (first (twoStream w c c L u).value L u n)
  constructor
  · rcases h.1 with e | ⟨a, b, m⟩
    · exact .inl e
    exact .inr ⟨⟨a, by omega, m⟩, by omega, by omega⟩
  · rintro d ⟨⟨a, b, m⟩, _, _⟩
    exact h.2 d ⟨a, by omega, m⟩

private def leftQuery (w : Nat → α) (n c L H : Nat) : Timed Nat :=
  let a := max L (c + 1)
  let b := min H (n - c)
  if a ≤ b then
    let s := probe w 0 c a (b + 1)
    ⟨bestHit s.value id (n + 1), s.work + 1⟩
  else ⟨n + 1, 1⟩

private theorem left_spec :
    Best (fun d => AtScale w n c L H d ∧ c < d ∧ c + d ≤ n) n (leftQuery w n c L H).value := by
  unfold leftQuery
  dsimp only
  split
  · obtain ⟨sound, complete⟩ := bestHit_spec (probe_spec w 0 c (max L (c + 1)) (min H (n - c) + 1))
      id (fun a b c ab _ => Nat.le_trans (Nat.min_le_left a c) ab) (n + 1)
    constructor
    · rcases sound with e | ⟨i, ⟨l, r, m⟩, e⟩
      · exact .inl e
      dsimp only
      rw [e]
      change _ ∨ AtScale w n c L H i ∧ c < i ∧ c + i ≤ n
      exact .inr ⟨⟨by omega, by omega, (left_iff (by omega) (by omega)).mpr m⟩,
        by omega, by omega⟩
    · rintro d ⟨⟨a, b, m⟩, l, r⟩
      clear sound
      exact complete d ⟨by omega, by omega, (left_iff l r).mp m⟩
  · refine ⟨.inl rfl, ?_⟩
    rintro d ⟨⟨_, _, _⟩, _, _⟩
    omega

private def rightQuery (w : Nat → α) (n c L H : Nat) : Timed Nat :=
  let a := max L (n - c + 1)
  let b := min H c
  if a ≤ b then
    let s := probe w c (n - c) (c - b) (c - a + 1)
    ⟨bestHit s.value (fun i => c - i) (n + 1), s.work + 1⟩
  else ⟨n + 1, 1⟩

private theorem right_spec (hc : c ≤ n) :
    Best (fun d => AtScale w n c L H d ∧ d ≤ c ∧ n < c + d) n (rightQuery w n c L H).value := by
  unfold rightQuery
  dsimp only
  split
  · obtain ⟨sound, complete⟩ := bestHit_spec
      (probe_spec w c (n - c) (c - min H c) (c - max L (n - c + 1) + 1))
      (fun i => c - i) (by intros; omega) (n + 1)
    constructor
    · rcases sound with e | ⟨i, ⟨l, r, m⟩, e⟩
      · exact .inl e
      dsimp only
      rw [e]
      refine .inr ⟨⟨by omega, by omega, (right_iff (by omega) (by omega) hc).mpr ?_⟩,
        by omega, by omega⟩
      rwa [show c - (c - i) = i by omega]
    · rintro d ⟨⟨a, b, m⟩, l, r⟩
      clear sound
      have e := complete (c - d) ⟨by omega, by omega, (right_iff l r hc).mp m⟩
      rwa [show c - (c - d) = d by omega] at e
  · refine ⟨.inl rfl, ?_⟩
    rintro d ⟨⟨_, _, _⟩, _, _⟩
    omega

private def bothQuery (n c p L H : Nat) :=
  if L ≤ p ∧ p ≤ H ∧ c < p ∧ n < c + p then p else n + 1

omit [DecidableEq α] in
private theorem both_spec (hp : Least (Period w n) p) :
    Best (fun d => AtScale w n c L H d ∧ c < d ∧ n < c + d ∧ d = p) n
      (bothQuery n c p L H) := by
  unfold bothQuery
  split
  · rename_i h
    refine ⟨.inr ⟨⟨h.1, h.2.1, hp.1.localAt _⟩, h.2.2.1, h.2.2.2, rfl⟩, ?_⟩
    rintro d ⟨_, _, _, rfl⟩
    exact Nat.le_refl _
  · refine ⟨.inl rfl, ?_⟩
    rintro d ⟨⟨_, _, _⟩, _, _, rfl⟩
    omega

def localStep (w : Nat → α) (n c p L H : Nat) : Timed Nat :=
  let a := internalQuery w n c L H
  let b := leftQuery w n c L H
  let z := rightQuery w n c L H
  ⟨min (min a.value b.value) (min z.value (bothQuery n c p L H)),
   a.work + b.work + z.work + 2⟩

private theorem localStep_spec (hp : Least (Period w n) p) (hc : c ≤ n)
    (hl : 0 < L) (h2 : H < 2 * L) :
    Best (fun d => AtScale w n c L H d ∧ (c < d → n < c + d → d = p))
      n (localStep w n c p L H).value := by
  have both := (internal_spec (w := w) (n := n) (c := c) hl h2).union
    (left_spec (w := w) (n := n) (c := c) (L := L) (H := H))
  have all := both.union ((right_spec (w := w) (L := L) (H := H) hc).union
    (both_spec (c := c) (L := L) (H := H) hp))
  refine ⟨?_, ?_⟩
  · rcases all.1 with e | cases
    · exact .inl e
    right
    rcases cases with (⟨m, a, _⟩ | ⟨m, _, a⟩) | ⟨m, a, _⟩ | ⟨m, _, _, eq⟩
    · exact ⟨m, fun l _ => False.elim (Nat.not_lt_of_ge a l)⟩
    · exact ⟨m, fun _ r => False.elim (Nat.not_lt_of_ge a r)⟩
    · exact ⟨m, fun l _ => False.elim (Nat.not_lt_of_ge a l)⟩
    · exact ⟨m, fun _ _ => eq⟩
  · rintro d ⟨m, ext⟩
    apply all.2
    rcases Nat.lt_or_ge c d with l | l <;> rcases Nat.lt_or_ge n (c + d) with r | r
    · exact .inr (.inr ⟨m, l, r, ext l r⟩)
    · exact .inl (.inr ⟨m, l, r⟩)
    · exact .inr (.inl ⟨m, l, r⟩)
    · exact .inl (.inl ⟨m, l, r⟩)

private theorem localStep_work (w : Nat → α) (n c p : Nat) (h2 : H < 2 * L) :
    (localStep w n c p L H).work ≤ 26 * L := by
  have a : (internalQuery w n c L H).work ≤ 10 * L := by
    have := twoStream_work w c c (by omega : min H (min c (n - c)) < 2 * L)
    unfold internalQuery
    dsimp only
    omega
  have b : (leftQuery w n c L H).work ≤ 7 * L := by
    have := probe_work w 0 c (max L (c + 1)) (min H (n - c) + 1)
    unfold leftQuery
    dsimp only
    split <;> dsimp only <;> omega
  have z : (rightQuery w n c L H).work ≤ 7 * L := by
    have := probe_work w c (n - c) (c - min H c) (c - max L (n - c + 1) + 1)
    unfold rightQuery
    dsimp only
    split <;> dsimp only <;> omega
  unfold localStep
  dsimp only
  omega

/-- Even a missed query returns at least the current lower scale. -/
theorem localStep_lower (hp : Least (Period w n) p) (hc : c ≤ n)
    (hl : 0 < L) (h2 : H < 2 * L) (cap : L ≤ n) :
    L ≤ (localStep w n c p L H).value := by
  rcases (localStep_spec hp hc hl h2).1 with eq | ⟨⟨lo, _, _⟩, _⟩ <;> omega

/-- A query returning the sentinel cannot have reached the scale of
the global period. This also bounds the next scale in the loop. -/
theorem localStep_bounds (hp : Least (Period w n) p) (hc : c ≤ n)
    (hl : 0 < L) (h2 : H < 2 * L) (hn : H ≤ n) (lp : L ≤ p) :
    let q := localStep w n c p L H
    q.value ≤ n + 1 ∧ q.work ≤ 26 * L ∧ (n < q.value → H < p) := by
  obtain ⟨sound, best⟩ := localStep_spec hp hc hl h2
  refine ⟨?_, localStep_work w n c p h2, ?_⟩
  · rcases sound with equal | ⟨⟨_, hi, _⟩, _⟩ <;> omega
  · intro miss
    apply Nat.lt_of_not_ge
    intro reached
    have := best p ⟨⟨lp, reached, hp.1.localAt c⟩, fun _ _ => rfl⟩
    have := hp.1.2.1
    omega

def localLoop (w : Nat → α) (n c p : Nat) : Nat → Nat → Nat → Timed Nat
  | 0, _, cost => ⟨p, cost⟩
  | f + 1, L, cost =>
    let q := localStep w n c p L (min (2 * L - 1) n)
    let charge := cost + q.work + 1
    if q.value ≤ n then ⟨q.value, charge⟩ else localLoop w n c p f (2 * L) charge

private theorem localLoop_spec {fuel cost : Nat} (hp : Least (Period w n) p)
    (hc : c ≤ n) (hd : Least (Local w n c) d) (hl : 0 < L) (hle : L ≤ d)
    (hclock : d < fuel + L) :
    (localLoop w n c p fuel L cost).value = d ∧
    (localLoop w n c p fuel L cost).work + 27 * L ≤ cost + 54 * d := by
  have hdp := hd.2 p (hp.1.localAt _)
  have hpn := hp.1.2.1
  have both (l : c < d) (r : n < c + d) : d = p :=
    Nat.le_antisymm hdp (hp.2 d ((both_iff l r (by omega)).mp hd.1))
  induction fuel generalizing L cost with
  | zero => omega
  | succ f ih =>
    let H := min (2 * L - 1) n
    have h2 : H < 2 * L := by omega
    have bound := localStep_work w n c p h2
    obtain ⟨sound, best⟩ := localStep_spec hp hc hl h2
    have ready (h : d ≤ H) := best d ⟨⟨hle, h, hd.1⟩, both⟩
    let q := localStep w n c p L H
    change (q.value = _ ∨ _) at sound
    change q.work ≤ _ at bound
    change d ≤ H → q.value ≤ d at ready
    rw [localLoop]
    change (if q.value ≤ n then ⟨q.value, cost + q.work + 1⟩ else
      localLoop w n c p f (2 * L) (cost + q.work + 1)).value = d ∧
      (if q.value ≤ n then ⟨q.value, cost + q.work + 1⟩ else
      localLoop w n c p f (2 * L) (cost + q.work + 1)).work + 27 * L ≤ cost + 54 * d
    split
    · rename_i ok
      have qh : q.value ≤ H ∧ d ≤ q.value := by
        rcases sound with e | ⟨⟨_, le, m⟩, _⟩
        · omega
        · exact ⟨le, hd.2 _ m⟩
      exact ⟨Nat.le_antisymm (ready (by omega)) qh.2, by dsimp only; omega⟩
    · have large : H < d := by
        apply Nat.lt_of_not_ge
        intro e
        have := ready e
        omega
      have next := ih (cost := cost + q.work + 1) (L := 2 * L)
        (by omega) (by omega) (by omega)
      exact ⟨next.1, by omega⟩

/-- The global period has already been obtained by `period`. The recursion
only doubles the scale after a whole distance class has been excluded. -/
def localPeriod (w : Nat → α) (n p c : Nat) : Timed Nat :=
  if c = 0 ∨ c = n then ⟨1, 1⟩ else localLoop w n c p n 1 0

private theorem local_result (hp : Least (Period w n) p) (hc : c ≤ n)
    (hd : Least (Local w n c) d) :
    (localPeriod w n p c).value = d ∧ (localPeriod w n p c).work ≤ 54 * d := by
  have hpos := hd.1.1
  unfold localPeriod
  split
  · have h := hd.2 1 ⟨by decide, fun _ _ _ _ => by omega⟩
    dsimp only
    omega
  · have hdn := Nat.le_trans (hd.2 p (hp.1.localAt c)) hp.1.2.1
    have ans := localLoop_spec (fuel := n) (cost := 0) hp hc hd
      (by decide : 0 < 1) hpos (by omega)
    exact ⟨ans.1, by omega⟩

theorem localPeriod_eq (hp : Least (Period w n) p) (hc : c ≤ n) :
    (localPeriod w n p c).value = mu w n c :=
  (local_result hp hc (mu_spec w (Nat.lt_of_lt_of_le hp.1.1 hp.1.2.1) c)).1

theorem localPeriod_spec (hp : Least (Period w n) p) (hc : c ≤ n) :
    Least (Local w n c) (localPeriod w n p c).value := by
  rw [localPeriod_eq hp hc]
  exact mu_spec w (Nat.lt_of_lt_of_le hp.1.1 hp.1.2.1) c

theorem localPeriod_work (hp : Least (Period w n) p) (hc : c ≤ n) :
    (localPeriod w n p c).work ≤ 54 * mu w n c :=
  (local_result hp hc (mu_spec w (Nat.lt_of_lt_of_le hp.1.1 hp.1.2.1) c)).2

end Leftmost.PrimitiveOps
