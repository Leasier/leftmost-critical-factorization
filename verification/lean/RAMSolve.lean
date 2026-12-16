import RAMScan
import RAMGS
import RAMQueryPeriod
import RAMQueryLongest
import RAMQueryLocal
import RAMCandidate
import RAMPack
import Main

/-!
# Composing all calls from a length and the read-only input

The period is retained both for preprocessing and for the final answer.
A separate program projects the cut alone. All arithmetic, search and
matching operations used here have implementations in the fixed language.
-/
namespace Leftmost.RAM

open PrimitiveOps TimedScan

def scan_impl : Impl Scan.args Scan.Valid Scan.out Scan.pot := by
  have lists := cells_impl probe_impl leftEnd_impl rightEnd_impl testSame_impl
  exact Scan.impl (localPeriod_impl probe_impl)
    (Move.impl extend_impl (readPair_impl lists) (rankCall_impl lists) grid_impl refresh_impl)

namespace Solver

def periodOf (a : Tape) (n : Nat) := (period a.w n).value
def cutOf (a : Tape) (n : Nat) := (solve a.w n).value
def args (n : Nat) := [n]
def pre (a : Tape) (n : Nat) := n = a.n
def cost (_ : Tape) (n : Nat) := n
def out (a : Tape) (n : Nat) := [periodOf a n,cutOf a n]
def start (a : Tape) (n : Nat) : Scan.Frame :=
  ⟨n,periodOf a n,cutOf a n,initial a.w n (periodOf a n)⟩

variable {a : Tape} {n : Nat}

theorem valid (hn : pre a n) : Scan.Valid a (start a n) := by
  have pos : 0 < n := (show n = a.n from hn).symm ▸ a.pos
  have result := main_result a.w pos
  have pr : Problem a.w n (periodOf a n) (cutOf a n) := ⟨result.1,result.2.1⟩
  exact ⟨hn,pr,initial_valid pr,⟨n,pr.follows⟩⟩

variable {I : Type} {C : Ctx I} {len p : I → Nat}

def firstCut (size : Num C len) (gp : Num C p)
    (hn : ∀ i, C.ok i → len i = (C.a i).n)
    (hp : ∀ i, C.ok i → Least (Period (C.a i).w (len i)) (p i))
    (budget : ∀ i, C.ok i → C.budget i = len i) :
    Num C (fun i => (initial (C.a i).w (len i) (p i)).cut) := by
  let work := fun i : I => p i ≠ 1
  let D := C.on work
  have best : Num D (fun i => (longest (C.a i).w (len i) (p i)).value) := by
    refine Impl.call (longest_impl probe_impl) (C := D) (fun i => (len i,p i))
      ((size.cons gp).on work) ?_ ⟨39,?_⟩
    · intro i hi
      change len i = (C.a i).n ∧ Least (Period (C.a i).w (C.a i).n) (p i)
      rw [← hn i hi.1]
      exact ⟨rfl,hp i hi.1⟩
    · intro i hi
      have pos := (hp i hi.1).1.1
      have ne : p i ≠ 1 := hi.2
      change (longest (C.a i).w (len i) (p i)).work ≤ 39 * (C.budget i + 1)
      rw [budget i hi.1]
      exact Nat.le_trans (longest_work (hp i hi.1) (by omega)) (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have lenEq : Num D (fun i => repeatLength (C.a i).w (len i) (p i)) := by
    apply best.congr
    intro i hi
    have pos := (hp i hi.1).1.1
    have ne : p i ≠ 1 := hi.2
    exact longest_eq (hp i hi.1) (by omega)
  exact Num.ite (gp.eq (Num.lit C 1)) (Num.lit _ 0) (lenEq.add (Num.lit D 1))

/-- Keep the generated code from normalizing during type checking of
clients. Its type carries the evaluation, width and time proofs. -/
opaque impl : Impl args pre out cost := by
  intro k
  let C := context args pre cost k
  have n : Num C (fun i => i.2) := Num.reg C 0 (fun _ => rfl)
  have ok (i) (hi : C.ok i) := valid (a := i.1) (n := i.2) hi.1
  have gp : Num C (fun i => periodOf i.1 i.2) := by
    refine Impl.call (period_impl probe_impl) (C := C) (fun i => i.2) n
      (fun _ h => h.1) ⟨22,?_⟩
    intro i hi
    exact Nat.le_trans (period_work i.1.w (ok i hi).problem.positive)
      (Nat.mul_le_mul_left 22 (Nat.le_succ i.2))
  refine Num.save gp ?_
  intro D p old
  have first := firstCut (old n) p (fun i hi => (ok i hi).size)
    (fun i hi => (ok i hi).problem.period) (fun _ _ => rfl)
  have levels := (p.log2 (Pay.of_le (fun i hi => (ok i hi).problem.period.1.2.1))).add (Num.lit D 1)
  have registers := (old n).cons (p.cons (levels.cons (first.cons (Num.lit D 0))))
  have answer := scan_impl.call (C := D) (fun i => start i.1 i.2) registers
    (fun i hi => ok i hi) ⟨5239,by
      intro i hi
      have e : i.2 = i.1.n := hi.1
      change Scan.pot i.1 (start i.1 i.2) ≤ 5239 * (i.2+1)
      exact Nat.le_trans (ok i hi).budget (Nat.mul_le_mul_left _ (by omega))⟩
  exact p.cons answer

opaque cut_impl : Impl args pre (fun a n => [cutOf a n]) cost :=
  fun k => (impl k).drop 1

end Solver
end Leftmost.RAM
