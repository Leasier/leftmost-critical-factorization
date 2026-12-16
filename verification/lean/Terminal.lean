import Threshold

/-!
# Intrinsic threshold of a terminal block (Definition 3.1, Lemma 3.2)

The first eligible rotation must have *positive* offset. We find a critical
cut in the second copy by reversing the two-copy word, then transfer smaller
squares and failed comparisons between that word and arbitrary contexts.
-/

namespace Leftmost

universe u
variable {α : Type u} {w F : Nat → α} {n d e i j x H C N t : Nat}

def reversed (w : Nat → α) (n : Nat) := fun i => w (n-1-i)

theorem Period.reverse (hp : Period w n d) : Period (reversed w n) n d := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro i hi
  have eq := hp.2.2 (n-1-(i+d)) (by omega)
  rw [show n-1-(i+d)+d = n-1-i by omega] at eq
  exact eq.symm

theorem Local.reverse (hl : Local w n i d) (hi : i ≤ n) :
    Local (reversed w n) n (n-i) d := by
  refine ⟨hl.1, ?_⟩
  intro j lo hj hn
  have eq := hl.2 (n-1-(j+d)) (by omega) (by omega) (by omega)
  rw [show n-1-(j+d)+d = n-1-j by omega] at eq
  exact eq.symm

theorem exists_late_critical (hp : Least (Period w n) d) :
    ∃ j, n < j+d ∧ Critical w n d j := by
  have rev : Least (Period (reversed w n) n) d := by
    refine ⟨hp.1.reverse, ?_⟩
    intro e he
    apply hp.2
    refine ⟨he.1, he.2.1, ?_⟩
    intro i hi
    have eq := he.reverse.2.2 i hi
    unfold reversed at eq
    rwa [show n-1-(n-1-i) = i by omega, show n-1-(n-1-(i+e)) = i+e by omega] at eq
  obtain ⟨i, id', h, _, hmin⟩ := exists_early_critical rev
  refine ⟨n-i, by omega, by omega, hp.1.localAt _, ?_⟩
  intro e he
  have hl := he.reverse (by omega)
  rw [show n-(n-i) = i by omega] at hl
  exact hmin e hl

/-- Indexing a length-`d` word cyclically. Its length-`d` factor at `t` is
the rotation by `t`, and its first `2*d` letters form `FF`. -/
def cycle (F : Nat → α) (d : Nat) := fun i => F (i % d)

def Primitive (F : Nat → α) (d : Nat) : Prop :=
  0 < d ∧ ∀ r, 0 < r → r < d → ¬ (∀ i, i < d → F i = F ((i+r) % d))

theorem cycle_step (F : Nat → α) (d i : Nat) : cycle F d (i+d) = cycle F d i := by
  simp [cycle, Nat.add_mod_right]

theorem primitive_iff : Primitive F d ↔ Least (Period (cycle F d) (2*d)) d := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨⟨hd, by omega, fun i _ => (cycle_step F d i).symm⟩, ?_⟩
    intro e he
    apply Nat.le_of_not_gt
    intro ed
    apply h e he.1 ed
    intro i hi
    have eq := he.2.2 i (by omega)
    simpa only [cycle, Nat.mod_eq_of_lt hi] using eq
  · intro hp
    refine ⟨hp.1.1, ?_⟩
    intro e he ed rot
    apply Nat.not_le_of_gt ed
    apply hp.2
    refine ⟨he, by omega, ?_⟩
    intro i _
    have eq := rot (i%d) (Nat.mod_lt _ hp.1.1)
    rw [Nat.mod_add_mod] at eq
    exact eq

/-- The two copies of `F` meet at cut `H`. -/
structure Copies (F : Nat → α) (d : Nat) (w : Nat → α) (n H : Nat) : Prop where
  left : d ≤ H
  right : H+d ≤ n
  run : Run w (H-d) H d
  same : ∀ i, i < d → w (H+i) = F i

theorem Event.copies (ev : Event w n x d H) : Copies (slice w H) d w n H := by
  have hx := ev.start
  exact ⟨Nat.le_trans ev.left hx, Nat.le_of_lt ev.stop,
    fun i hi hj => ev.run i (by omega) hj, fun _ _ => rfl⟩

theorem Copies.eq (h : Copies F d w n H) (hi : i < 2*d) :
    w (H-d+i) = cycle F d i := by
  have hl := h.left
  rcases Nat.lt_or_ge i d with a | a
  · rw [cycle, Nat.mod_eq_of_lt a, h.run (H-d+i) (by omega) (by omega),
        show H-d+i+d = H+i by omega]
    exact h.same i a
  · rw [cycle, Nat.mod_eq_sub_mod a, Nat.mod_eq_of_lt (show i-d < d by omega),
        show H-d+i = H+(i-d) by omega]
    exact h.same (i-d) (by omega)

theorem Copies.restrict (h : Copies F d w n H) (ht : t ≤ d) (hl : Local w n (H+t) e) :
    Local (cycle F d) (2*d) (d+t) e := by
  have bound := h.left
  have hb := h.right
  refine ⟨hl.1, ?_⟩
  intro i lo hi hn
  rw [← h.eq (by omega : i < 2*d), ← h.eq hn, ← Nat.add_assoc]
  exact hl.2 (H-d+i) (by omega) (by omega) (by omega)

theorem Copies.embed (h : Copies F d w n H) (he : e ≤ d) (hr : t+e ≤ d)
    (hl : Local (cycle F d) (2*d) (d+t) e) : Local w n (H+t) e := by
  have hb := h.left
  refine ⟨hl.1, ?_⟩
  intro i lo hi _
  have eq := hl.2 (i-(H-d)) (by omega) (by omega) (by omega)
  rw [← h.eq (by omega : i-(H-d) < 2*d), ← h.eq (by omega : i-(H-d)+e < 2*d),
    show H-d+(i-(H-d)) = i by omega, show H-d+(i-(H-d)+e) = i+e by omega] at eq
  exact eq

variable [DecidableEq α]

/-- The two copies contain a whole unbordered length-`d` factor at `C`.
Hence they cannot have a smaller period, even when `F` itself has a border. -/
theorem Threshold.primitive (th : Threshold w n x d H C N) : Primitive (slice w H) d := by
  have hd := th.weight
  have ch := th.ch
  have hn := th.hn
  have nc := th.nc
  have stop := th.stop
  have h := th.toEvent.copies
  have hl := h.left
  apply primitive_iff.mpr
  refine ⟨⟨by omega, by omega, fun i _ => (cycle_step _ _ i).symm⟩, ?_⟩
  intro e he
  apply Nat.le_of_not_gt
  intro ed
  apply unbordered_right th.atC (by omega) e he.1 ed
  intro i lo hi
  have eq := he.2.2 (i-(H-d)) (by omega)
  rw [← h.eq (by omega : i-(H-d) < 2*d), ← h.eq (by omega : i-(H-d)+e < 2*d),
    show H-d+(i-(H-d)) = i by omega, show H-d+(i-(H-d)+e) = i+e by omega] at eq
  exact eq

/-- A reference formula for the distance in Definition 3.1.
The scan learns this distance when it reaches the threshold. -/
def intrinsic (F : Nat → α) (d : Nat) := reach (cycle F d) (2*d) d d - d

/-- The first large cut in the second copy exists strictly inside that copy. -/
theorem Primitive.first (h : Primitive F d) (hd : 1 < d) :
    let f := intrinsic F d
    0 < f ∧ f < d ∧ Least (Local (cycle F d) (2*d) (d+f)) d ∧
    ∀ t, 0 < t → t < f →
      mu (cycle F d) (2*d) (d+t) < d ∧ t + mu (cycle F d) (2*d) (d+t) < d := by
  let v := cycle F d
  let y := reach v (2*d) d d
  have hp := primitive_iff.mp h
  have hn : 0 < 2*d := by omega
  obtain ⟨j, size, jn, crit⟩ := exists_late_critical hp
  have je : j < 2*d := by
    apply Nat.lt_of_not_ge
    intro hj
    have := crit.2 1 ⟨by decide, fun i lo hi hi' => by omega⟩
    omega
  have jm : mu v (2*d) j = d := (mu_spec v hn j).unique crit
  have first : Least (fun z => d+1 ≤ z ∧ d ≤ mu v (2*d) z) y :=
    seek_least (fun z => d ≤ mu v (2*d) z) (d+1) (2*d-d)
      ⟨j, by omega, by omega, by omega⟩
  have dy := first.1.1
  have yj := first.2 j ⟨by omega, by omega⟩
  have atY : Least (Local v (2*d) y) d :=
    ⟨hp.1.localAt _, fun e he => Nat.le_trans first.1.2 ((mu_spec v hn y).2 _ he)⟩
  change 0 < y-d ∧ y-d < d ∧ Least (Local v (2*d) (d+(y-d))) d ∧ _
  rw [show d+(y-d) = y by omega]
  refine ⟨by omega, by omega, atY, ?_⟩
  intro t ht hty
  change mu v (2*d) (d+t) < d ∧ t + mu v (2*d) (d+t) < d
  change t < y-d at hty
  have small : mu v (2*d) (d+t) < d := by
    apply Nat.lt_of_not_ge
    intro big
    have := first.2 (d+t) ⟨by omega, big⟩
    omega
  refine ⟨small, ?_⟩
  apply Nat.lt_of_not_ge
  intro bad
  have localAtT := (mu_spec v hn (d+t)).1
  have := atY.2 _ (localAtT.later (by omega) (by omega))
  omega

/-- The first such offset is the least positive unbordered rotation.
In particular, even if F is unbordered, rotation zero is excluded. -/
theorem intrinsic_spec (h : Primitive F d) (hd : 1 < d) :
    Least (fun t => 0 < t ∧ t < d ∧ Unbordered (cycle F d) t d) (intrinsic F d) := by
  obtain ⟨pos, lt, m, before⟩ := h.first hd
  have u := unbordered_left m (by omega) (by omega)
  rw [show d+intrinsic F d-d = intrinsic F d by omega] at u
  refine ⟨⟨pos, lt, u⟩, ?_⟩
  rintro t ⟨ht, _, unb⟩
  apply Nat.le_of_not_gt
  intro early
  let e := mu (cycle F d) (2*d) (d+t)
  obtain ⟨(small : e < d), (room : t+e < d)⟩ := before t ht early
  have hl : Local (cycle F d) (2*d) (d+t) e :=
    (mu_spec _ (by omega : 0 < 2*d) _).1
  have ep := hl.1
  apply unb (d-e) (by omega) (by omega)
  intro i lo hi
  have eq := hl.2 (i+(d-e)) (by omega) (by omega) (by omega)
  rw [show i+(d-e)+e = i+d by omega, cycle_step] at eq
  exact eq.symm

/-- Lemma 3.2 in an arbitrary surrounding word. Earlier local periods equal
the ones in `FF`, and their complete squares lie within the two copies. -/
theorem terminal_threshold (h : Primitive F d) (hd : 1 < d) (cp : Copies F d w n H) :
    let f := intrinsic F d
    Least (fun i => H < i ∧ d ≤ mu w n i) (H+f) ∧
    ∀ t, 0 < t → t < f →
      mu w n (H+t) = mu (cycle F d) (2*d) (d+t) ∧ mu w n (H+t) < d ∧
      H-d + mu w n (H+t) ≤ H+t ∧ (H+t) + mu w n (H+t) ≤ H+d := by
  have hl := cp.left
  have hr := cp.right
  have hn : 0 < n := by omega
  obtain ⟨pos, lt, m, before⟩ := h.first hd
  have prior : ∀ t, 0 < t → t < intrinsic F d →
      mu w n (H+t) = mu (cycle F d) (2*d) (d+t) ∧ mu w n (H+t) < d ∧
      H-d + mu w n (H+t) ≤ H+t ∧ H+t + mu w n (H+t) ≤ H+d := by
    intro t ht htf
    obtain ⟨small, room⟩ := before t ht htf
    have amb := mu_spec w hn (H+t)
    have sub := mu_spec (cycle F d) (by omega : 0 < 2*d) (d+t)
    have a := sub.2 _ (cp.restrict (by omega) amb.1)
    have b := amb.2 _ (cp.embed (by omega) (by omega) sub.1)
    omega
  refine ⟨⟨⟨by omega, m.2 _ (cp.restrict (by omega) (mu_spec w hn _).1)⟩, ?_⟩, prior⟩
  rintro i ⟨hi, big⟩
  apply Nat.le_of_not_gt
  intro early
  have small := (prior (i-H) (by omega) (by omega)).2.1
  rw [show H+(i-H) = i by omega] at small
  omega

theorem Threshold.intrinsic_eq (th : Threshold w n x d H C N) :
    N = H + intrinsic (slice w H) d :=
  th.first.unique (terminal_threshold th.primitive th.weight th.toEvent.copies).1

/-- The block equality checked by a target certificate is enough to transfer
the exact threshold distance, including between different surrounding words. -/
theorem Threshold.transfer {v : Nat → α} {m y G : Nat}
    (th : Threshold w n x d H C N) (ev : Event v m y d G)
    (same : ∀ i, i < d → w (H+i) = v (G+i)) :
    reach v m d G = G + (N-H) := by
  have cp : Copies (slice w H) d v m G :=
    ⟨ev.copies.left, ev.copies.right, ev.copies.run, fun i hi => (same i hi).symm⟩
  rw [th.intrinsic_eq, Nat.add_sub_cancel_left]
  exact ev.threshold.first.unique (terminal_threshold th.primitive th.weight cp).1

end Leftmost
