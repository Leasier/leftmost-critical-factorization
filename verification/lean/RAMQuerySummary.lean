import RAMGSInterface
import RAMQuerySave

/-!
# Constant-time operations on summaries

A summary is represented by four words. Testing membership uses two
endpoint comparisons and a remainder. Choosing the best endpoint can
also be implemented from these four words, with no matching loop.
-/

namespace Leftmost.RAM.Query

open PrimitiveOps Window

variable {I : Type} {C : Ctx I} {s : I → Summary} {p h lo hi d fb : I → Nat}

theorem summary_length (s : Summary) : (summary s).length = 4 := by
  cases s <;> rfl

def match_words (gs : ProbeImpl) (start : Num C p) (len : Num C h)
    (low : Num C lo) (high : Num C hi)
    (ok : ∀ i, C.ok i → TimedScan.QueryFits (C.a i).w (C.a i).n (p i) (h i) (lo i) (hi i))
    (pay : Pay C (fun i => (probe (C.a i).w (p i) (h i) (lo i) (hi i)).work)) :
    Can C (fun i => summary (probe (C.a i).w (p i) (h i) (lo i) (hi i)).value) :=
  Impl.call gs (fun i => (p i, h i, lo i, hi i))
    (start.cons (len.cons (low.cons high))) ok pay

/-- An unused gap in an empty or singleton summary is zero. Skip the
remainder instruction on that path, preserving Lean's total operation. -/
private def remainder {u v : I → Nat} (x : Num C u) (y : Num C v) :
    Num C (fun i => u i % v i) := by
  apply Num.branch (y.eq (Num.lit C 0))
  · refine Num.congr (x.on _) ?_
    intro i hi
    simp [hi.2]
  · exact (x.mod y).on _

def membership (data : Can C (fun i => summary (s i))) (pos : Num C d) :
    Test C (fun i => contains (s i) (d i) = true) := by
  have tag := data.get 0
  have x := data.get 1
  have y := data.get 2
  have z := data.get 3
  have one := (tag.eq (Num.lit C 1)).and (pos.eq x)
  have residue := (remainder (pos.sub x) (y.sub x)).eq (Num.lit C 0)
  have many := (tag.eq (Num.lit C 2)).and ((x.le pos).and ((pos.le z).and residue))
  apply Test.congr (one.or many)
  intro i _
  cases s i <;> simp [summary, contains]

def best (data : Can C (fun i => summary (s i))) (fallback : Num C fb)
    (f : I → Nat → Nat)
    (map : ∀ x, Num C x → Num C (fun i => f i (x i))) :
    Num C (fun i => bestHit (s i) (f i) (fb i)) := by
  have tag := data.get 0
  have x := map _ (data.get 1)
  have z := map _ (data.get 3)
  have nonempty := Num.ite (tag.eq (Num.lit C 1)) (x.on _) ((x.min z).on _)
  refine Num.congr (Num.ite (tag.eq (Num.lit C 0)) (fallback.on _) (nonempty.on _)) ?_
  intro i _
  cases s i <;> rfl

end Leftmost.RAM.Query
