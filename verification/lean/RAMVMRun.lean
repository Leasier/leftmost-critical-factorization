import RAMVMCompiler
import RAMVMSafety
import RAMVMSize
import RAMCalc

/-!
# From a certified tuple calculation to an executable ROM

Compilation takes place once. The emitted code, capacity, width
multiplier and time coefficient are functions of the source program.
No input length, alphabet or comparison result enters this compilation.
-/

namespace Leftmost.RAM

namespace VM

structure Executable where
  rom : ROM
  data : Nat
  scale : Nat
  rate : Nat

def Executable.env (p : Executable) (same : Nat → Nat → Bool) (n : Nat) : Env :=
  ⟨same,n,p.scale,p.rom⟩

def Executable.workspace (p : Executable) := (p.data+24)*p.scale

def Executable.linear (p : Executable) := 2*p.rate+1

def compile (k : Nat) (p : Code) (ticks : Nat) : Executable :=
  let rom := assemble k p
  let d := cells k p
  ⟨rom,d,multiplier k d rom,factor k*ticks⟩

variable {d k n t : Nat} {same : Nat → Nat → Bool} {w : Nat → Nat}
  {p : Code} {xs ys : List Nat} {rom : ROM}

theorem initial_fits (h : Bound n k xs) (room : xs.length < d) :
    FileFits n (multiplier k d rom) (initial d xs) := by
  refine ⟨?_,fits_zero ..,fits_zero ..,fits_zero ..,fits_zero ..⟩
  intro i hi
  rw [initial,Vector.getElem_ofFn]
  dsimp only
  cases i with
  | zero => exact fits_below (fits_d n k d rom) (Nat.le_of_lt room)
  | succ j =>
    simp only [List.getElem?_cons_succ]
    by_cases inside : j < xs.length
    · rw [List.getElem?_eq_getElem inside]
      exact (h.2 _ (List.getElem_mem inside)).mono (multiplier_ge ..)
    rw [List.getElem?_eq_none (Nat.le_of_not_gt inside)]
    exact fits_zero ..

/-- Execution is independent of unused cells and the initial scratch
registers. They may contain arbitrary representable words. -/
theorem from_tuple (hs : Machine.Agree same w n) (ev : Eval w n k p xs ys t)
    {s : File (cells k p)} (input : Tuple s.mem 0 xs)
    (ok : FileFits n (multiplier k (cells k p) (assemble k p)) s) :
    Halts ⟨same,n,multiplier k (cells k p) (assemble k p),assemble k p⟩
      s ys (factor k*t+1) (space k (cells k p) (assemble k p)) := by
  let d := cells k p
  let rom := assemble k p
  let e : Env := ⟨same,n,multiplier k d rom,rom⟩
  have avail : 0 + cells k p ≤ d := by simp [d]
  obtain ⟨a,r,out,_⟩ := simulate (e := e) hs (fits_d ..) (multiplier_ge ..) ev avail
    (placed same n e.k k p) input
  rw [Nat.zero_add] at r
  have total := room avail
  have len := ev.bounds.2.1
  exact halts r (stop ..) out ok (by omega)

theorem execute (hs : Machine.Agree same w n) (ev : Eval w n k p xs ys t) :
    Halts ⟨same,n,multiplier k (cells k p) (assemble k p),assemble k p⟩
      (initial (cells k p) xs) ys (factor k*t+1) (space k (cells k p) (assemble k p)) := by
  have total := room (p := p) (k := k) (b := 0) (d := cells k p) (by simp)
  have len := ev.bounds.1.1
  exact from_tuple hs ev (initial_tuple (by omega)) (initial_fits ev.bounds.1 (by omega))

end VM

variable {I : Type} {C : Ctx I} {v : I → List Nat}

def Can.executable (h : Can C v) := VM.compile h.k h.code h.ticks

theorem Can.word_ram (h : Can C v) (i : I) (ok : C.ok i)
    {same : Nat → Nat → Bool} (hs : Machine.Agree same (C.a i).w (C.a i).n) :
    let p := h.executable
    VM.Halts (p.env same (C.a i).n) (VM.initial p.data (C.arg i)) (v i)
      (p.rate * (C.budget i+1) + 1) p.workspace := by
  obtain ⟨t,ev,bound⟩ := h.run i ok
  have steps := Nat.mul_le_mul_left (VM.factor h.k) bound
  rw [← Nat.mul_assoc] at steps
  exact (VM.execute hs ev).mono (Nat.succ_le_succ steps) (Nat.le_refl _)

end Leftmost.RAM
