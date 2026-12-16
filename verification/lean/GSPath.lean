import GSPeriods

/-!
# Stripping short fourth powers

Remove whole leading copies until at least three but fewer than four remain.
The next root must be strictly larger. Inside a primitive triple of period
`d`, any sequence of such strips with roots less than `d` consumes less than
one copy. This bounds the prefix left for naive verification by the matcher.

The paths here are proofs. The executable preprocessing keeps only a cut
position and an integer lower target for the next period search.
-/

namespace Leftmost.GS

open Window PrimitiveOps

universe u
variable {α : Type u} {w : Nat → α} {a b x n m i d e r q : Nat}

variable {z c k t : Nat} {s : Scope}

/-- Distance to move in one batch of equal root lengths. -/
def strip (s : Scope) : Nat :=
  let j := s.extent - 3*s.root
  j - j % s.root

theorem First.strip_size (f : First w a n s) :
    s.root ≤ strip s ∧ strip s + 3*s.root ≤ s.extent ∧
    s.extent < strip s + 4*s.root := by
  have lo := f.lower
  have pos := f.power.pos
  have rem := Nat.mod_lt (s.extent-3*s.root) pos
  have mult : s.root ∣ strip s := Nat.dvd_sub_mod _
  have distance : 0 < strip s := by simp only [strip]; omega
  refine ⟨Nat.le_of_dvd distance mult, ?_⟩
  simp only [strip]
  omega

private theorem aligned (h : Band w a n d) (div : d ∣ t) (fits : t+m ≤ n) :
    Same w a (a+t) m := by
  obtain ⟨k, rfl⟩ := div
  induction k with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact fun _ _ => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at fits ⊢
    intro i hi
    rw [show a+(d*k+d)+i = a+d*k+i+d by omega]
    exact (ih (by omega) i hi).trans (h _ (by omega) (by omega))

private theorem reverse_copy (h : Same w a b n) : Same w b a n :=
  fun i hi => (h i hi).symm

/-- A single batch between absolute positions `a` and `b`, ending in a
remaining suffix whose fourth powers all have larger roots. -/
structure Batch (w : Nat → α) (z a b r : Nat) : Prop where
  pos : 0 < r
  moved : a+r ≤ b
  band : Band w a (b-a+3*r) r
  least : ∀ e, 0 < e → Band w a (2*r) e → r ≤ e
  larger : ∀ e, Power w b (z-b) e → r < e

theorem First.batch (f : First w a n s) (hz : a+n = z) :
    Batch w z a (a+strip s) s.root := by
  obtain ⟨len, lo, hi⟩ := f.strip_size
  have pos := f.power.pos
  have upper := f.upper
  refine ⟨pos, by omega, f.band.sub (by omega) (by omega), f.triple.least, ?_⟩
  intro e p
  have eps := p.pos
  have fits := p.fits
  apply Nat.lt_of_not_ge
  intro small
  by_cases same : e = s.root
  · subst e
    have : strip s + 4*s.root ≤ s.extent := by
      apply f.maximal _ (by omega)
      intro i left right
      by_cases earlier : i < a + strip s
      · exact f.band _ left (by omega)
      exact p.band _ (by omega) (by omega)
    omega
  by_cases before : strip s + 4*e ≤ s.extent
  · have align := aligned f.band (show s.root ∣ strip s from Nat.dvd_sub_mod _) before
    have per := Band.transfer (reverse_copy align) (Nat.le_refl _) p.band
    have := f.least e ⟨eps, by omega, per⟩
    omega
  · have per := f.band.extend pos (x := a+strip s) (e := e) (by omega) (by omega)
      (p.band.sub (by omega) (by omega))
    have := f.triple.least e eps (per.sub (by omega) (by omega))
    omega

/-- Translate primitivity to any complete triple inside a batch. -/
private theorem Batch.triple (b : Batch w z a c r) (left : a ≤ x) (right : x ≤ c) :
    Triple w x r := by
  have pos := b.pos
  refine ⟨pos, b.band.sub left (by omega), ?_⟩
  intro e he pe
  apply Nat.le_of_not_gt
  intro smaller
  have per := b.band.extend pos left (e := e) (by omega) (pe.sub (by omega) (by omega))
  exact Nat.not_le_of_gt smaller (b.least e he (per.sub (by omega) (by omega)))

private theorem Triple.transfer (p : Triple w b d) (copy : Same w a b (3*d)) :
    Triple w a d := by
  refine ⟨p.pos, Band.transfer (reverse_copy copy) (Nat.le_refl _) p.band, ?_⟩
  intro e pos pe
  exact p.least e pos (Band.transfer copy (by omega) pe)

/-- A primitive triple cannot contain `d` consecutive comparisons at
any positive smaller distance. -/
private theorem Triple.exclude (p : Triple w a d) (pos : 0 < r) (small : r < d)
    (left : a ≤ b) (right : b < a+d) (seed : Band w b (d+r) r) : False := by
  have per := p.band.extend p.pos left (by omega) seed
  exact Nat.not_le_of_gt small (p.least r pos (per.sub (by omega) (by omega)))

/-- A chain of batches with strictly increasing roots below `k`. -/
inductive Path (w : Nat → α) (z a : Nat) : Nat → Nat → Prop
  | nil (k : Nat) : Path w z a a k
  | snoc {b c r k : Nat} : Path w z a b r → Batch w z b c r → r < k → Path w z a c k

theorem Path.start (path : Path w z a b k) : a ≤ b := by
  induction path with
  | nil => exact Nat.le_refl _
  | snoc _ step _ ih => have := step.moved; omega

theorem Path.recap (path : Path w z a b k) (power : Power w b (z-b) r) :
    Path w z a b r := by
  cases path with
  | nil => exact .nil _
  | snoc prev step _ => exact .snoc prev step (step.larger _ power)

/-- No chain can cross the first copy of a primitive triple if all
its roots are smaller than the period.

Suppose the last batch of period `r` crosses `a+d`. At that point we
see three copies of `r`. Translating back by `d` puts a primitive triple
of period `r` at `a`. Induction for the shorter path puts the start of
the batch before `a+r`. Its overlap with the original triple would then
force period `r` on the original square. -/
theorem Path.bound (path : Path w z a b k) :
    ∀ d, k ≤ d → Triple w a d → b < a+d := by
  induction path with
  | nil => intro d _ p; have := p.pos; omega
  | @snoc b c r k earlier step small ih =>
    intro d hkd p
    have pos := step.pos
    have move := step.moved
    have left := earlier.start
    have right := ih d (by omega) p
    have avoid := p.exclude pos (by omega) left right
    apply Nat.lt_of_not_ge
    intro cross
    have narrow : 3*r < d := by
      apply Nat.lt_of_not_ge
      intro wide
      exact avoid (step.band.sub (by omega) (by omega))
    have copy := p.band.copy (Nat.le_refl a) (m := 3*r) (by omega)
    have back := (step.triple (by omega : b ≤ a+d) cross).transfer copy
    have near := ih r (Nat.le_refl _) back
    exact avoid (step.band.sub (by omega) (by omega))

/-- The latest discovered second period `k` is the only extra quantity
needed from earlier searches. A proof records its original location. -/
def Ready (w : Nat → α) (p h u k : Nat) : Prop :=
  (u = 0 ∧ k = 0) ∨
  ∃ a, a ≤ p+k ∧ a+4*k ≤ p+h ∧ Triple w a k ∧ Path w (p+h) a (p+u) k

variable {p h u : Nat}

theorem Ready.size (ok : Ready w p h u k) : u ≤ 2*k ∧ 2*k ≤ h-u ∧ u ≤ h := by
  rcases ok with ⟨_, _⟩ | ⟨a, _, _, tr, path⟩
  · omega
  have := path.bound k (Nat.le_refl _) tr
  omega

theorem Ready.short (ok : Ready w p h u k) (f : First w (p+u) (h-u) s)
    (small : s.root < k) : Ready w p h (u+strip s) k := by
  have fits := ok.size.2.2
  rcases ok with ⟨_, _⟩ | ⟨a, l, b, tr, path⟩
  · omega
  have power := f.power
  rw [show h-u = p+h-(p+u) by omega] at power
  refine Or.inr ⟨a, l, b, tr, ?_⟩
  rw [← Nat.add_assoc]
  exact .snoc (path.recap power) (f.batch (by omega)) small

theorem Ready.next (ok : Ready w p h u k) (f : First w (p+u) (h-u) s)
    (large : k ≤ s.root) (found : Found w (p+u) (h-u) s d) :
    3*k < d ∧ Ready w p h (u+strip s) d := by
  obtain ⟨_, _, _⟩ := ok.size
  have lower := f.lower
  have beyond := found.beyond
  have fit := found.power.fits
  refine ⟨by omega, Or.inr ⟨p+u, by omega, by omega, found.triple (.inr f), ?_⟩⟩
  rw [← Nat.add_assoc]
  exact .snoc (.nil _) (f.batch (by omega)) (by omega)

end Leftmost.GS
