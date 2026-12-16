import RAMCandidateLookup
import RAMCandidateGrid

/-!
# Compiling a complete candidate cell

The window parameters are evaluated once. A descending grid loop
prepends the records of each anchor to the accumulated suffix. Its
output is exactly the forward candidate table, of length at most 224
words. A cell beyond the input has no active anchors.
-/

namespace Leftmost.RAM

open Candidate.Grid TimedScan

def cells_impl (gs : ProbeImpl) (left : LeftEndImpl) (right : RightEndImpl)
    (test : TestSameImpl) : CellsImpl := by
  intro k
  let C := context queryArgs
    (fun a x => x.1 = a.n ∧ bandScale x.2.1 ≤ a.n)
    (fun _ x => bandScale x.2.1) k
  let cell (i : Tape × Query3) : Cell := ⟨i.2.1, i.2.2.1, min (i.2.1 + 5) i.2.2.2⟩
  have size : Num C (fun i => (cell i).n) := Num.reg C 0 (fun _ => rfl)
  have size := size.narrow (k := 1) (fun i hi => (Fits.size i.1.n).down (Nat.le_of_eq hi.1.1))
  have band : Num C (fun i => (cell i).b) := Num.reg C 1 (fun _ => rfl)
  have raw : Num C (fun i => i.2.2.2) := Num.reg C 2 (fun _ => rfl)
  have index : Num C (fun i => (cell i).index) := (size.add (Num.lit C 5)).min raw
  have scale := band.bandScale (fun _ hi => hi.1.2)
  have base := index.mul scale
  have low := base.sub ((Num.lit C 4).mul scale)
  have high := size.min (base.add ((Num.lit C 3).mul scale))
  have width := (Num.lit C 1).max (scale.div (Num.lit C 8))
  have residue := (band.mod (Num.lit C 8)).narrow (k := 3)
    (fun _ _ => (Fits.lit _ 7).down (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))))
  have lower := scale.add (residue.mul width)
  have upper := ((Num.lit C 2).mul scale).min (lower.add width)
  have header : Can C (fun i => (cell i).header) :=
    low.cons (high.cons (base.cons (scale.cons (width.cons (lower.cons upper)))))
  let init (i : Tape × Query3) : State := ⟨cell i, (cell i).count, []⟩
  have input : Can C (fun i => args (init i)) := by
    let D := C.replace header
    apply header.follow
    have lo : Num D (fun i => (cell i).low) := Num.reg D 0 (fun _ => rfl)
    have hi : Num D (fun i => (cell i).high) := Num.reg D 1 (fun _ => rfl)
    have h : Num D (fun i => bandWidth (cell i).b) := Num.reg D 4 (fun _ => rfl)
    have count := (Num.lit D 56).min ((hi.sub lo).div h)
    exact count.cons (Can.input D)
  have prog := Impl.call (Candidate.Grid.impl gs left right test header.result.limit)
    init input (fun i hi =>
      ⟨hi.1.1, hi.1.2, header.result.bound i hi, Nat.min_le_left _ _,
        by simp only [init, Cell.count, List.length_nil]; omega, fun _ h => nomatch h⟩)
    ⟨57, fun _ _ => Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.min_le_left 56 _))⟩
  have actual : Can C (fun i => pairs (cells i.1.w i.2.1 i.2.2.1 i.2.2.2).value) := by
    apply prog.congr
    intro i _
    rw [← cap_eq, cells_value, out, List.append_nil, complete_grid (C.a i).w (cell i)]
    rfl
  refine ⟨actual.code, actual.k, actual.ticks, ⟨224, 1, ?_⟩, actual.run⟩
  intro i hi
  have eq : i.2.1 = i.1.n := hi.1.1
  dsimp only
  rw [eq]
  exact cells_data ..

end Leftmost.RAM
