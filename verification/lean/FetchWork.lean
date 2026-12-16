import CandidateWork
import Pending
import Resources

/-!
# Work of certificate lookup and extension

Every call here returns the same value as its specification on the given
input. Candidate construction uses the normalized matching charge in `Probe`.
Index lookup or a search for a rank is charged for the entire candidate list,
even if it returns early. Both unbounded loops below are tail-recursive.
-/

namespace Leftmost.TimedScan

open PrimitiveOps Amortized

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α} {n i d b cell rank start fuel : Nat}

def cells (w : Nat → α) (n b cell : Nat) : Timed (List (Nat × Nat)) :=
  candidateList w n (bandScale b) (bandWidth b) (bandLo b) (bandHi b) (cell * bandScale b)

theorem cells_value : (cells w n b cell).value = cellList w n b cell :=
  candidateList_eq _ _ _ _ _ _ _

theorem cells_work (w : Nat → α) (n b cell : Nat) :
    (cells w n b cell).work + (cells w n b cell).value.length + 1 ≤ 2633 * bandScale b := by
  have hL := bandScale_pos b
  have h := twice_bandWidth_le b
  have c := candidateList_work w n (cell * bandScale b) hL
    (show bandWidth b ≤ bandScale b by omega) (bandHi_le b)
  have len := candidates_length w n (bandScale b) (bandWidth b)
    (bandLo b) (bandHi b) (cell * bandScale b)
  rw [cells_value]
  unfold cellList cells
  omega

def readPair (w : Nat → α) (n b cell rank : Nat) : Timed (Option (Nat × Nat)) :=
  let xs := cells w n b cell
  ⟨xs.value[rank]?, xs.work + xs.value.length + 1⟩

theorem readPair_value :
    (readPair w n b cell rank).value = decode w n b cell rank := by
  simp only [readPair, cells_value, decode]

theorem readPair_work (w : Nat → α) (n b cell rank : Nat) :
    (readPair w n b cell rank).work ≤ 2633 * bandScale b :=
  cells_work _ _ _ _

def rankCall (w : Nat → α) (n d H : Nat) : Timed (Option Nat) :=
  let xs := cells w n (bucket d) (H / scale d)
  ⟨xs.value.idxOf? (d,H), xs.work + xs.value.length + 1⟩

theorem rankCall_value {H : Nat} : (rankCall w n d H).value = rankOf w n d H := by
  simp only [rankCall, cells_value, rankOf]

theorem rankCall_work (w : Nat → α) (n H : Nat) (hd : 0 < d) :
    (rankCall w n d H).work ≤ 2633 * d := by
  have h := cells_work w n (bucket d) (H / scale d)
  rw [bandScale_bucket hd] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (scale_le hd))

def nearCall (w : Nat → α) (n i d : Nat) (s : Slots) (b : Nat) :
    Timed (Option (Nat × Nat)) :=
  match (s b).pending with
  | none => ⟨none, 1⟩
  | some p =>
    let result := readPair w n b (recoverCell (i / bandScale b) p.residue) p.rank
    let selected := match result.value with
      | none => none
      | some (a,G) => if 2*a ≤ d ∧ 3*d < 7*a then some (a,G) else none
    ⟨selected, result.work + 1⟩

theorem nearCall_value {s : Slots} : (nearCall w n i d s b).value = nearEntry w n i d s b := by
  unfold nearCall nearEntry waiting unpackPending
  cases (s b).pending <;> simp only [Option.bind_none, Option.bind_some, readPair_value]
  split <;> rename_i h <;> rw [h]

theorem nearCall_work (w : Nat → α) (n i d : Nat) (s : Slots) (b : Nat) :
    (nearCall w n i d s b).work ≤ 2633 * bandScale b + 1 := by
  unfold nearCall
  cases (s b).pending with
  | none => simp
  | some p => exact Nat.add_le_add_right (readPair_work _ _ _ _ _) _

def pickLoop (f : Nat → Timed (Option (Nat × Nat))) : Nat → Nat → Timed (Option (Nat × Nat))
  | 0, acc => ⟨none, acc⟩
  | b+1, acc =>
    let result := f b
    match result.value with
    | some pair => ⟨some pair, acc + result.work⟩
    | none => pickLoop f b (acc + result.work)

theorem pickLoop_value (f : Nat → Timed (Option (Nat × Nat))) (b acc : Nat) :
    (pickLoop f b acc).value = pick (fun i => (f i).value) b := by
  induction b generalizing acc with
  | zero => rfl
  | succ b ih =>
    rw [pickLoop, pick]
    dsimp only
    cases (f b).value <;> simp only [ih]

theorem pickLoop_work (f : Nat → Timed (Option (Nat × Nat))) (b acc : Nat)
    (bound : ∀ j, (f j).work ≤ 2633 * bandScale j + 1) :
    (pickLoop f b acc).work ≤ acc + 2633 * total bandScale b + b := by
  induction b generalizing acc with
  | zero => simp [pickLoop, total]
  | succ b ih =>
    have step := bound b
    have lower := ih (acc + (f b).work)
    rw [pickLoop, total]
    dsimp only
    split
    · dsimp only
      omega
    · omega

def sourceCall (w : Nat → α) (n i d : Nat) (s : Slots) :=
  pickLoop (nearCall w n i d s) (bucket d + 1) 0

theorem sourceCall_value {s : Slots} :
    (sourceCall w n i d s).value = source w n i d s := by
  simp only [sourceCall, pickLoop_value, nearCall_value, source]

theorem sourceCall_work (w : Nat → α) (n i d : Nat) (s : Slots) :
    (sourceCall w n i d s).work ≤ 2633 * total bandScale (bucket d + 1) + (bucket d + 1) := by
  simpa only [Nat.zero_add, sourceCall] using
    pickLoop_work (nearCall w n i d s) (bucket d + 1) 0 (nearCall_work _ _ _ _ _)

/-- Count every comparison during the rightward extension. -/
def extendLoop (w : Nat → α) (d : Nat) : Nat → Nat → Nat → Timed Nat
  | 0, i, acc => ⟨i, acc⟩
  | fuel+1, i, acc =>
    if w i ≠ w (i+d) then ⟨i, acc+1⟩ else extendLoop w d fuel (i+1) (acc+1)

theorem extendLoop_spec (w : Nat → α) (d fuel i acc : Nat) :
    (extendLoop w d fuel i acc).value = seek (fun t => w t ≠ w (t+d)) i fuel ∧
    (extendLoop w d fuel i acc).work + i ≤ (extendLoop w d fuel i acc).value + 1 + acc := by
  induction fuel generalizing i acc with
  | zero => simp [extendLoop, seek]; omega
  | succ fuel ih =>
    rw [extendLoop, seek]
    split
    · exact ⟨rfl, by dsimp only; omega⟩
    · obtain ⟨h, cost⟩ := ih (i+1) (acc+1)
      exact ⟨h, by omega⟩

def extensionCall (w : Nat → α) (n i d : Nat) :=
  extendLoop w d (n-d-i) i 0

theorem extensionCall_value : (extensionCall w n i d).value = extend w n i d :=
  (extendLoop_spec _ _ _ _ _).1

theorem extensionCall_work {q : Nat} (hq : extend w n i d < q) :
    (extensionCall w n i d).work ≤ q - i := by
  have h : (extensionCall w n i d).work + i ≤ (extensionCall w n i d).value + 1 + 0 :=
    (extendLoop_spec _ _ _ _ _).2
  rw [extensionCall_value] at h
  omega

end Leftmost.TimedScan
