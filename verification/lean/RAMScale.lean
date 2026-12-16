import RAMQuerySave
import Packing

/-!
# Dyadic scales

A logarithm is a loop of divisions by two. The decreasing argument pays
for all iterations, including when this program is used for a local period.
A known band index needs only one division and a shift.
-/
namespace Leftmost.RAM

theorem Fits.size (n : Nat) : Fits n 1 n := by
  unfold Fits
  rw [Nat.one_mul]
  by_cases h : n = 0
  · subst n
    exact Nat.two_pow_pos _
  exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

variable {I : Type} {C : Ctx I} {f b d : I → Nat}

def Small.size (C : Ctx I) : Small C (fun i => (C.a i).n) :=
  ⟨1,fun _ _ => Fits.size _⟩

def Num.pow2 (h : Num C f) (hb : Small C (fun i => 2 ^ f i)) :
    Num C (fun i => 2 ^ f i) := by
  have h' : Small C (fun i => 1 <<< f i) := hb.down (by simp [Nat.one_shiftLeft])
  exact ((Num.lit C 1).shl h h').congr (fun _ _ => Nat.one_shiftLeft _)

def Num.bandScale (h : Num C b) (hb : ∀ i, C.ok i → Leftmost.bandScale (b i) ≤ (C.a i).n) :
    Num C (fun i => Leftmost.bandScale (b i)) :=
  (h.div (Num.lit C 8)).pow2 ((Small.size C).down hb)

namespace Log
abbrev State := Nat × Nat

def args (x : State) := [x.1,x.2]
def pre (k : Nat) (a : Tape) (x : State) := Fits a.n k (x.1 + x.2)
def out (_ : Tape) (x : State) := [x.2 + x.1.log2]
def pot (_ : Tape) (x : State) := x.1
def fee (_ : Tape) (_ : State) := 0
def step (_ : Tape) (x : State) : Sum (List Nat) State :=
  if 2 ≤ x.1 then .inr (x.1/2,x.2+1) else .inl [x.2]

def impl (k : Nat) : Impl args (pre k) out pot := by
  apply Impl.loop (step := step) (fee := fee)
  · refine ⟨max k 2,fun a x h => ⟨Nat.le_max_right _ _,?_⟩⟩
    unfold pre at h
    intro z hz
    apply (h.mono (Nat.le_max_left k 2)).down
    simp [args] at hz
    omega
  · intro a x hx
    by_cases big : 2 ≤ x.1
    · simp only [step, ite_eq_left big, out, pot, fee, pre]
      refine ⟨Fits.down hx (by omega),?_,by omega⟩
      rw [Nat.log2_def x.1,ite_eq_left big]
      simp
      omega
    · simp [step,big,out,pot,fee,Nat.log2_def x.1]
  · intro l
    let D := context args (pre k) fee l
    have u : Num D (fun i => i.2.1) := Num.reg D 0 (fun _ => rfl)
    have j : Num D (fun i => i.2.2) := Num.reg D 1 (fun _ => rfl)
    have yes := (Num.lit D 1).cons ((u.div (Num.lit D 2)).cons (j.add (Num.lit D 1)))
    have no := (Num.lit D 0).cons j
    apply Can.congr (Can.ite ((Num.lit D 2).le u) (yes.on _) (no.on _))
    intro i _
    simp only [step]
    split <;> rfl
end Log

def Num.log2 (h : Num C d) (pay : Pay C d) : Num C (fun i => (d i).log2) := by
  obtain ⟨k,hk⟩ := h.small
  have r := (Log.impl k).call (C := C) (fun i => (d i,0)) (h.cons (Num.lit C 0)) (fun i hi => hk i hi) pay
  have v : Num C (fun i => (d i).log2) := r.congr (fun _ _ => by simp [Log.out])
  exact v.narrow (fun i hi => (hk i hi).down (Nat.log2_le_self _))

def Num.scale (h : Num C d) (pay : Pay C d) : Num C (fun i => Leftmost.scale (d i)) := by
  apply (h.log2 pay).pow2
  apply (h.small.add (Num.lit C 1).small).down
  intro i _
  by_cases e : d i = 0
  · simp [e]
  exact Nat.le_succ_of_le (scale_le (Nat.pos_of_ne_zero e))

def Num.bucket (h : Num C d) (pay : Pay C d) : Num C (fun i => Leftmost.bucket (d i)) := by
  apply (h.log2 pay).save
  intro D power old
  have s : Num D (fun i => Leftmost.scale (d i)) := by
    apply power.pow2
    apply ((old h).small.add (Num.lit D 1).small).down
    intro i _
    by_cases e : d i = 0
    · simp [e]
    exact Nat.le_succ_of_le (scale_le (Nat.pos_of_ne_zero e))
  have w := (Num.lit D 1).max (s.div (Num.lit D 8))
  exact ((Num.lit D 8).mul power).add (((old h).sub s).div w)

end Leftmost.RAM
