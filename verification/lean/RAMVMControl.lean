import RAMVMCode

/-!
# Control flow on the register machine

The only backward branches are the copy loop and the tail recursion
of a compiled `Code.loop`. In particular, a repeated call reuses the
same cells and starts at the same program address.
-/

namespace Leftmost.RAM.VM

variable {k b d pc t u : Nat} {e : Env} {p q g : List Instr} {xs ys zs : List Nat}
  {s : File d}

theorem pair_run (hd : Fits e.n e.k d) (avail : above k (above k b)+k < d)
    (hx : xs.length ≤ k) (hout : (ys++zs).length ≤ k)
    (l : Block e d (above k b) p xs ys t)
    (r : Block e d (above k (above k b)) q xs zs u) :
    Block e d b (pair k b p q) xs (ys++zs) (t+u+factor k) := by
  intro pc s here x
  dsimp only [pair] at here ⊢
  have low : b+k < above k b := Nat.lt_succ_self _
  have high : above k b + k < above k (above k b) := Nat.lt_succ_self _
  have len := hout
  rw [List.length_append] at len
  obtain ⟨a,copyA,xa,sa⟩ := clone_run hd here.left x (by omega) (by omega)
  obtain ⟨f,first,yl,af⟩ := l here.right.left xa
  have xf := x.keep (sa.trans af) (by omega)
  obtain ⟨c,copyB,xc,fc⟩ := clone_run hd here.right.right.left xf (by omega) (by omega)
  obtain ⟨g,second,zr,cg⟩ := r here.right.right.right.left xc
  have yg := yl.keep (fc.trans cg) (by omega)
  have rest := here.right.right.right.right
  obtain ⟨a',combine,payload,ga⟩ := join_run hd rest.left yg zr (by omega) (by omega)
  let h := {a' with mem := write a'.mem b 0}
  have erase := Forward.mov rest.right a'
  obtain ⟨blank,ah⟩ := clear (s := a') (b := b) (by omega)
  have yh : Tuple h.mem (above k b) (ys++zs) := by
    refine ⟨?_,?_⟩
    · exact (read_other _ (by omega) _).trans payload.length
    · intro j hj
      exact (read_other _ (by omega) _).trans (payload.data j hj)
  obtain ⟨o,writeB,out,ho⟩ := join_run hd rest.right.tail (s := h) blank yh
    (by simp only [List.nil_append]; omega) (by omega)
  rw [List.nil_append] at out
  have run := (((((copyA.trans first).trans copyB).trans second).trans combine).trans erase).trans writeB
  refine ⟨o,?_,out,?_⟩
  · simp only [List.length_append,List.length_cons,← Nat.add_assoc] at run ⊢
    exact run.mono (by unfold factor; omega)
  · exact ((((((sa.trans af).trans fc).trans cg).trans ga).trans ah).trans ho).mono (by omega)

theorem select_run {a v : Nat} (h : At e pc (select a p q)) (inside : a+1 < d)
    (tag : Tuple s.mem a [v]) (input : Tuple s.mem b xs)
    (arm : if v = 0 then Block e d b q xs ys t else Block e d b p xs ys t) :
    ∃ out : File d, Runs e pc s (pc+(select a p q).length) out (t+2) ∧
      Tuple out.mem b ys ∧ Keeps s.mem out.mem b := by
  have flag : read s.mem (a+1) = v := tag.data 0 (by simp)
  unfold select at h
  by_cases zero : v = 0
  · rw [ite_eq_left zero] at arm
    have skip : Runs e pc s (pc+1+p.length+1) s 1 :=
      Runs.one h.head (by simp [Instr.exec,Arg.get,flag,zero,Nat.add_assoc])
    obtain ⟨out,r,y,keep⟩ := arm h.tail.right.tail input
    refine ⟨out,?_,y,keep⟩
    have run := skip.trans r
    rw [show pc+(select a p q).length = pc+1+p.length+1+q.length by simp [select]; omega]
    exact run.mono (by omega)
  · rw [ite_eq_right zero] at arm
    have go : Runs e pc s (pc+1) s 1 :=
      Runs.one h.head (by simp [Instr.exec,Arg.get,flag,zero])
    obtain ⟨out,r,y,keep⟩ := arm h.tail.left input
    have done : Runs e (pc+1+p.length) out (pc+(select a p q).length) out 1 :=
      Runs.one h.tail.right.head (by simp [Instr.exec,Arg.get,select]; omega)
    exact ⟨out,((go.trans r).trans done).mono (by omega),y,keep⟩

theorem branch_run {v : Nat} (hd : Fits e.n e.k d) (avail : above k b+k < d) (pos : 1 ≤ k)
    (hx : xs.length ≤ k) (test : Block e d (above k b) g xs [v] t)
    (arm : if v = 0 then Block e d b q xs ys u else Block e d b p xs ys u) :
    Block e d b (branch k b g p q) xs ys (t+u+factor k) := by
  intro pc s here input
  unfold branch at here ⊢
  have low : b+k < above k b := Nat.lt_succ_self _
  obtain ⟨a,copy,x,sa⟩ := clone_run hd here.left input (by omega) (by omega)
  obtain ⟨f,check,tag,af⟩ := test here.right.left x
  have xf := input.keep (sa.trans af) (by omega)
  obtain ⟨o,r,y,fo⟩ := select_run here.right.right (by omega) tag xf arm
  refine ⟨o,?_,y,((sa.trans af).trans fo).mono (by omega)⟩
  rw [List.length_append,List.length_append,← Nat.add_assoc,← Nat.add_assoc]
  exact ((copy.trans check).trans r).mono (by unfold factor; omega)

theorem stop_run (hd : Fits e.n e.k d) (avail : b+k < d)
    (hy : (0::ys).length ≤ k) (body : Block e d b p xs (0::ys) t) :
    Block e d b (repeatBlock b p) xs ys (t+factor k) := by
  intro pc s here x
  dsimp only [repeatBlock] at here ⊢
  obtain ⟨a,r,tag,sa⟩ := body here.left x
  have value : read a.mem (b+1) = 0 := tag.data 0 (by simp)
  have pos : 1 ≤ k := by rw [List.length_cons] at hy; omega
  have skip : Runs e (pc+p.length) a (pc+p.length+1+(dropBlock b 1).length+1) a 1 :=
    Runs.one here.right.head (by simp [Instr.exec,Arg.get,value,Nat.add_assoc])
  obtain ⟨o,v,y,ao⟩ := drop_run hd here.right.tail.right.tail tag (by omega)
  refine ⟨o,?_,y,(sa.trans ao).mono (by omega)⟩
  rw [List.length_append,List.length_cons,List.length_append,List.length_cons]
  rw [show pc + (p.length + ((dropBlock b 1).length +
      ((dropBlock b 1).length+1)+1)) = pc+p.length+1+(dropBlock b 1).length+1+
      (dropBlock b 1).length by omega]
  exact ((r.trans skip).trans v).mono (by unfold factor; omega)

theorem more_run (hd : Fits e.n e.k d) (avail : b+k < d)
    (hy : (1::ys).length ≤ k) (body : Block e d b p xs (1::ys) t)
    (again : Block e d b (repeatBlock b p) ys zs u) :
    Block e d b (repeatBlock b p) xs zs (t+u+factor k) := by
  intro pc s here x
  have layout := here
  dsimp only [repeatBlock] at layout
  obtain ⟨a,r,tag,sa⟩ := body layout.left x
  have value : read a.mem (b+1) = 1 := tag.data 0 (by simp)
  have pos : 1 ≤ k := by rw [List.length_cons] at hy; omega
  have go : Runs e (pc+p.length) a (pc+p.length+1) a 1 :=
    Runs.one layout.right.head (by simp [Instr.exec,Arg.get,value])
  obtain ⟨f,v,y,af⟩ := drop_run hd layout.right.tail.left tag (by omega)
  have back : Runs e (pc+p.length+1+(dropBlock b 1).length) f pc f 1 :=
    Runs.one layout.right.tail.right.head (by simp [Instr.exec]; omega)
  obtain ⟨o,rest,z,fo⟩ := again here (s := f) y
  exact ⟨o,((((r.trans go).trans v).trans back).trans rest).mono (by unfold factor; omega),
    z,((sa.trans af).trans fo).mono (by omega)⟩

end Leftmost.RAM.VM
