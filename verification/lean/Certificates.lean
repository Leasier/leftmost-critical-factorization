import Packing
import Candidates

/-!
# Candidate ranks

A bucket and an absolute cell determine the whole ordered candidate list.
A rank decodes to a unique pair, even when some pairs appear more than once.
-/

namespace Leftmost

universe u
variable {α : Type u} [DecidableEq α] {w : Nat → α}
variable {n x d H r : Nat}

def cellList (w : Nat → α) (n b cell : Nat) : List (Nat × Nat) :=
  candidates w n (bandScale b) (bandWidth b) (bandLo b) (bandHi b) (cell * bandScale b)

def decode (w : Nat → α) (n b cell rank : Nat) : Option (Nat × Nat) :=
  (cellList w n b cell)[rank]?

def rankOf (w : Nat → α) (n d H : Nat) : Option Nat :=
  (cellList w n (bucket d) (H / scale d)).idxOf? (d, H)

theorem rankOf_spec (he : rankOf w n d H = some r) :
    r < 112 ∧ decode w n (bucket d) (H / scale d) r = some (d, H) := by
  obtain ⟨hr, eq, _⟩ := List.idxOf?_eq_some_iff.mp he
  exact ⟨Nat.lt_of_lt_of_le hr (candidates_length _ _ _ _ _ _ _),
    (List.getElem?_eq_getElem hr).trans (congrArg some eq)⟩

theorem Event.ranked (ev : Event w n x d H) : ∃ r, rankOf w n d H = some r := by
  have hd := ev.least.1.1
  have hs := bandScale_bucket hd
  have h₁ := bucket_mem hd
  have h₂ := scale_le hd
  have h₃ := lt_twice_scale hd
  have hf := Nat.div_mul_le_self H (scale d)
  have hc := Nat.lt_div_mul_add (a := H) (scale_pos d)
  have hn := ev.stop
  have hx := ev.start
  have mem : (d, H) ∈ cellList w n (bucket d) (H / scale d) := by
    apply candidates_complete (bandWidth_pos _) (bandScale_le_eight_width _)
      (twice_bandWidth_le _) (by omega) (by omega) h₁.1 h₁.2 (bandHi_le _)
      (by rwa [hs]) (by rwa [hs]) hd ev.left hx (by omega) ev.run
      (fun _ => ev.mismatch)
    exact unbordered_left ev.least (by omega) ev.left
  cases h : rankOf w n d H with
  | none => exact False.elim ((List.idxOf?_eq_none_iff.mp h) mem)
  | some r => exact ⟨r, rfl⟩

end Leftmost
