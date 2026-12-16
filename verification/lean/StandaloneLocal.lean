import PrimitiveSpace

/-!
# Local period without preprocessing (Appendix C)

The packed scan already knows the global period. A standalone query does
not. Until a dyadic interval reaches distances external on both sides, the
fourth case is empty, so a sentinel global period produces exactly the
same step. Only when that case becomes possible do we compute the period
and continue the preprocessed query at the current scale. At that point
`n < 4 * μ(c)`, so the additional period search costs `O(μ(c))`.
-/

namespace Leftmost.PrimitiveOps

open Window TimedScan

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α} {n c p L H fuel cost : Nat}

/-- No distance through `H` is doubly external. -/
theorem localStep_sentinel (w : Nat → α) (L p : Nat) (small : H ≤ max c (n-c)) :
    localStep w n c (n+1) L H = localStep w n c p L H := by
  unfold localStep
  dsimp only
  congr 3
  change (if L ≤ n+1 ∧ n+1 ≤ H ∧ c < n+1 ∧ n < c+(n+1) then n+1 else n+1) =
    (if L ≤ p ∧ p ≤ H ∧ c < p ∧ n < c+p then p else n+1)
  split <;> split <;> omega

/-- Every remaining scale of a preprocessed local query is at most the
answer. This will pay for computing the global period on demand. -/
private theorem remaining_lower (hp : Least (Period w n) p) (hc : c ≤ n)
    (hl : 0 < L) (lp : L ≤ p) :
    L ≤ (localLoop w n c p fuel L cost).value := by
  have pn := hp.1.2.1
  induction fuel generalizing L cost with
  | zero => exact lp
  | succ f ih =>
    have h2 : min (2*L-1) n < 2*L := by omega
    rw [localLoop]
    dsimp only
    split
    · exact localStep_lower hp hc hl h2 (by omega)
    · have := (localStep_bounds hp hc hl h2 (by omega) lp).2.2 (by omega)
      exact Nat.le_trans (show L ≤ 2*L by omega) (ih (by omega) (by omega))

/-- In early intervals `n+1` disables `bothQuery`. At the first interval
that can contain a doubly external distance, compute `p` exactly once
and hand the remaining search to `localLoop`. The extra tick accounts
for the handoff. -/
private def standaloneLoop (w : Nat → α) (n c : Nat) : Nat → Nat → Nat → Timed Nat
  | 0, _, cost => ⟨n+1, cost⟩
  | f+1, L, cost =>
    let H := min (2*L-1) n
    if max c (n-c) < H then
      let gp := period w n
      let rest := localLoop w n c gp.value (f+1) L cost
      ⟨rest.value, rest.work + gp.work + 1⟩
    else
      let q := localStep w n c (n+1) L H
      let next := cost + q.work + 1
      if q.value ≤ n then ⟨q.value, next⟩ else standaloneLoop w n c f (2*L) next

/-- Appendix C with no period argument. -/
def standaloneLocal (w : Nat → α) (n c : Nat) : Timed Nat :=
  if c = 0 ∨ c = n then ⟨1, 1⟩ else standaloneLoop w n c n 1 0

/-- The active frame carries fuel, the current dyadic interval and the
charge. At a handoff both the period computation and the remaining local
search have their own register and subcall bounds. -/
def StandaloneFrames (w : Nat → α) (n c : Nat) : Nat → Nat → Nat → Timed Nat → Prop
  | 0, _, _, _ => False
  | f+1, L, cost, out =>
    let H := min (2*L-1) n
    Fits n 1 (f+1) ∧ Fits n 1 L ∧ Fits n 1 H ∧ Fits n 7 cost ∧
    if max c (n-c) < H then
      let gp := period w n
      let rest := localLoop w n c gp.value (f+1) L cost
      BorderFrames w n n 1 0 0 gp ∧ Fits n 1 gp.value ∧ Fits n 6 gp.work ∧
      LocalFrames w n c gp.value (f+1) L cost rest ∧ Fits n 1 rest.value ∧
      Fits n 7 rest.work ∧ out = ⟨rest.value, rest.work + gp.work + 1⟩
    else
      let q := localStep w n c (n+1) L H
      let next := cost + q.work + 1
      LocalRequests w n c L H ∧ Fits n 2 q.value ∧ Fits n 6 q.work ∧
      if q.value ≤ n then Fits n 1 q.value ∧ Fits n 7 next ∧ out = ⟨q.value, next⟩
      else StandaloneFrames w n c f (2*L) next out

private theorem run_standalone (hp : Least (Period w n) p) (hc : c ≤ n)
    (hl : 0 < L) (lp : L ≤ p)
    (same : localLoop w n c p fuel L cost = localPeriod w n p c)
    (frames : LocalFrames w n c p fuel L cost (localPeriod w n p c)) :
    let out := standaloneLoop w n c fuel L cost
    out.value = mu w n c ∧ out.work ≤ 142 * mu w n c ∧
    StandaloneFrames w n c fuel L cost out := by
  have pn := hp.1.2.1
  have hn := Nat.lt_of_lt_of_le hp.1.1 pn
  have answer := localPeriod_eq hp hc
  have work := localPeriod_work hp hc
  induction fuel generalizing L cost with
  | zero => contradiction
  | succ f ih =>
    have low := remaining_lower (fuel := f+1) (cost := cost) hp hc hl lp
    rw [same, answer] at low
    have full := frames
    rw [LocalFrames] at frames
    dsimp only at frames
    obtain ⟨ff, fl, fh, fc, req, val, fee, tail⟩ := frames
    rw [standaloneLoop]
    dsimp only
    split
    · rename_i large
      have bound : n < 4 * mu w n c := by omega
      have gp := period_work w hn
      have gpEq := (period_spec w hn).unique hp
      have muBound := Nat.le_trans ((mu_spec w hn c).2 p (hp.1.localAt c)) pn
      simp only [StandaloneFrames, large, ↓reduceIte, gpEq, same, answer, true_and, and_true]
      exact ⟨by omega, ff, fl, fh, fc, period_space w hn, index_fits pn,
        scaled_fits (k := 5) (by omega), full, index_fits muBound,
        scaled_fits (k := 6) (by omega)⟩
    · rename_i small
      have eq := localStep_sentinel w L p (Nat.le_of_not_gt small)
      rw [eq]
      rw [localLoop] at same
      dsimp only at same
      split
      · rename_i done
        rw [ite_eq_left done] at same tail
        obtain ⟨fits, next, _⟩ := tail
        refine ⟨by rw [← answer, ← same], ?_, ?_⟩
        · rw [← same] at work
          dsimp only at work ⊢
          omega
        · simp only [StandaloneFrames, small, ↓reduceIte, eq, done, and_true]
          exact ⟨ff, fl, fh, fc, req, val, fee, fits, next⟩
      · rename_i missed
        rw [ite_eq_right missed] at same tail
        have h2 : min (2*L-1) n < 2*L := by omega
        have := (localStep_bounds hp hc hl h2 (by omega) lp).2.2 (by omega)
        obtain ⟨result, charge, rest⟩ := ih (by omega) (by omega) same tail
        refine ⟨result, charge, ?_⟩
        simp only [StandaloneFrames, small, ↓reduceIte, eq, missed]
        exact ⟨ff, fl, fh, fc, req, val, fee, rest⟩

/-- The top-level input and output registers and every frame of the search.
The two-word sentinel `n+1` never requires a matching request. -/
def StandaloneFits (w : Nat → α) (n c : Nat) : Prop :=
  let out := standaloneLocal w n c
  Fits n 1 n ∧ Fits n 1 c ∧ Fits n 1 (max c (n-c)) ∧ Fits n 2 (n+1) ∧
  Fits n 1 out.value ∧ Fits n 9 out.work ∧
  if c = 0 ∨ c = n then out = ⟨1, 1⟩ else StandaloneFrames w n c n 1 0 out

/-- A standalone query on any valid cut, with no precomputed data.
A handoff costs at most `22*n + 1` extra ticks and can arise only at
a scale `L ≤ μ(c)` with `n < 4*L`. The remaining work, including
all earlier steps, is the charge of the preprocessed query. -/
theorem standaloneLocal_correct (w : Nat → α) (hn : 0 < n) (hc : c ≤ n) :
    let out := standaloneLocal w n c
    Least (Local w n c) out.value ∧ out.work ≤ 142 * mu w n c ∧ StandaloneFits w n c := by
  have hp := period_spec w hn
  have hm := mu_spec w hn c
  have bound := Nat.le_trans (hm.2 _ (hp.1.localAt c)) hp.1.2.1
  have result :
      let out := standaloneLocal w n c
      out.value = mu w n c ∧ out.work ≤ 142 * mu w n c ∧
      if c = 0 ∨ c = n then out = ⟨1, 1⟩ else StandaloneFrames w n c n 1 0 out := by
    unfold standaloneLocal
    dsimp only
    split
    · rename_i edge
      have answer := localPeriod_eq hp hc
      rw [localPeriod, ite_eq_left edge] at answer
      exact ⟨answer, by dsimp only at answer ⊢; omega, rfl⟩
    · rename_i inside
      have frames := (local_space hp hc).2.2
      rw [ite_eq_right inside] at frames
      exact run_standalone hp hc (by decide) hp.1.1
        (by rw [localPeriod, ite_eq_right inside]) frames
  obtain ⟨answer, work, space⟩ := result
  exact ⟨by rw [answer]; exact hm, work, index_fits (Nat.le_refl _), index_fits hc,
    index_fits (by omega), scaled_fits (k := 1) (by omega), index_fits (by omega),
    scaled_fits (k := 8) (by omega), space⟩

end Leftmost.PrimitiveOps
