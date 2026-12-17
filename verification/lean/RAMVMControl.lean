import RAMVMCode

/-!
# Control flow on the register machine

The only backward branches are the copy loop and the tail recursion
of a compiled `Code.loop`. In particular, a repeated call reuses the
same cells and starts at the same program address.
-/

namespace Leftmost.RAM.VM

variable {k src b free d pc t u : Nat} {e : Env} {p q g : List Instr} {xs ys zs : List Nat}
  {s : File d}

/-- The validity bit is the returned tuple length. In particular, if
`xs.length ≤ j < k`, the copied word lies in the bank but is ignored.
Its initial contents are unrestricted. -/
theorem project_run {a j : Nat} (hd : Fits e.n e.k d)
    (order : b ≤ a) (space : a+k < d) (hx : xs.length ≤ k)
    (here : At e pc (project k b a j)) (x : Tuple s.mem b xs) :
    ∃ f : File d, Runs e pc s (pc+(project k b a j).length) f 2 ∧
      Tuple f.mem a ((xs.drop j).take 1) ∧
      ∀ i, i < a ∨ a+k < i → read f.mem i = read s.mem i := by
  unfold project at here ⊢
  split <;> rename_i hj
  · rw [ite_eq_left hj] at here
    let v := read s.mem (b+1+j)
    let n := ((xs.drop j).take 1).length
    let m := {s with mem := write s.mem (a+1) v}
    let f := {m with mem := write m.mem a n}
    have first : Runs e pc s (pc+1) m 1 := Runs.one here.head rfl
    have len : read m.mem b = xs.length :=
      (read_other _ (show a+1 ≠ b by omega) _).trans x.length
    have size : Machine.alu e.same e.n e.width .lt j xs.length = n := by
      change (if j < xs.length then 1 else 0) % _ = n
      have cmp : (if j < xs.length then 1 else 0) = n := by
        simp only [n,List.length_take,List.length_drop]
        split <;> omega
      rw [cmp]
      apply Nat.mod_eq_of_lt
      exact Nat.lt_of_le_of_lt (by simp only [n,List.length_take]; omega) hd
    have second : Runs e (pc+1) m (pc+2) f 1 :=
      Runs.one here.tail.head (by simp [Instr.exec,Arg.get,Dest.put,len,size,f])
    refine ⟨f,first.trans second,⟨read_write _ (by omega) _,?_⟩,?_⟩
    · intro i hi
      have zero : i = 0 := by simp only [List.length_take] at hi; omega
      subst i
      dsimp only [f,m,v]
      rw [Nat.add_zero,read_other _ (by omega),read_write _ (by omega),
        List.getElem_take,List.getElem_drop,Nat.add_zero]
      exact x.data j _
    · intro i hi
      dsimp only [f,m]
      rw [read_other _ (by omega),read_other _ (by omega)]
  · rw [ite_eq_right hj] at here
    rw [List.drop_eq_nil_of_le (by omega : xs.length ≤ j),List.take_nil]
    exact ⟨{s with mem := write s.mem a 0},
      (Runs.one here.head (s := s) (q := pc+1) (a := {s with mem := write s.mem a 0})
        rfl).mono (by decide),⟨read_write _ (by omega) _,by simp⟩,
      fun i hi => read_other _ (by omega) _⟩

theorem projection_eval {c : Code} {j : Nat} {w : Nat → Nat} {n : Nat}
    (ev : Eval w n k c xs ys t) (pick : projection? c = some j) :
    ys = (xs.drop j).take 1 := by
  have shape : c = .seq (.prim (.drop j)) (.prim (.take 1)) := by
    unfold projection? at pick
    split at pick <;> simp_all
  subst c
  cases ev with
  | seq l r => cases l; cases r; rfl

theorem pushWord_run {v : Nat} (hd : Fits e.n e.k d) (avail : b+k < d)
    (hout : (xs++[v]).length ≤ k) :
    Block e d k b b free (pushWord b v) xs (xs++[v]) 3 := by
  intro pc s here x
  simp only [List.length_append,List.length_singleton] at hout
  unfold pushWord at here
  let dst := b+1+xs.length
  let a := {s with j := dst}
  let f := {a with mem := write s.mem dst v}
  let g := {f with mem := write f.mem b (xs.length+1)}
  have addr : Runs e pc s (pc+1) a 1 := by
    have r := Forward.add hd here s (by simp only [Arg.get,x.length]; omega)
    simp only [Arg.get,Dest.put,x.length] at r
    exact r
  have append : Runs e (pc+1) a (pc+2) f 1 :=
    Forward.mov here.tail a (by dsimp only [a,dst]; check_ports)
  have len : read f.mem b = xs.length :=
    (read_other _ (show dst ≠ b by unfold dst; omega) _).trans x.length
  have save : Runs e (pc+2) f (pc+3) g 1 := by
    have r := Forward.add hd here.tail.tail f (by simp only [Arg.get,len]; omega)
    simp only [Arg.get,Dest.put,len] at r
    exact r
  refine ⟨g,(addr.trans append).trans save,⟨?_,?_⟩,?_⟩
  · simp [g,read_write _ (show b < d by omega)]
  · intro j hj
    dsimp only [g,f,dst]
    rw [read_other _ (by omega)]
    by_cases before : j < xs.length
    · rw [read_other _ (by omega),List.getElem_append_left before]
      exact x.data j before
    · simp only [List.length_append,List.length_singleton] at hj
      have eq : j = xs.length := by omega
      subst j
      simp [read_write _ (show b+1+xs.length < d by omega)]
  · intro j hj
    dsimp only [g,f,dst]
    rw [read_other _ (by omega),read_other _ (by omega)]

/-- The right result survives the left computation in the saved gap.
Only the right payload needs to be appended to the in-place result. -/
theorem pair_run (hd : Fits e.n e.k d) (order : src ≤ b)
    (low : b+k < free) (avail : free+k < d)
    (hx : xs.length ≤ k) (hout : (ys++zs).length ≤ k)
    (l : Block e d k src b (above k free) p xs ys t)
    (r : Block e d k src free (above k free) q xs zs u) :
    Block e d k src b free (pairAt b free p q) xs (ys++zs) (t+u+factor k) := by
  intro pc s here x
  unfold pairAt at here ⊢
  have len := hout
  rw [List.length_append] at len
  obtain ⟨f,right,z,sf⟩ := r here.left x
  have xf := x.keep sf.keeps (by omega)
  obtain ⟨g,left,y,fg⟩ := l here.right.left xf
  have high : free+k < above k free := Nat.lt_succ_self _
  have zg : Tuple g.mem free zs := by
    refine ⟨(fg _ (by omega)).trans z.length,fun j hj => ?_⟩
    exact (fg _ (by omega)).trans (z.data j hj)
  obtain ⟨o,combine,out,go⟩ := join_run hd here.right.right y zg (by omega) (by omega)
  refine ⟨o,?_,out,?_⟩
  · rw [List.length_append,List.length_append,← Nat.add_assoc,← Nat.add_assoc]
    exact ((right.trans left).trans combine).mono (by unfold factor; omega)
  · intro j hj
    rw [go _ (by omega),fg _ (by omega),sf.keeps _ (by omega)]

theorem select_run {a v : Nat} (h : At e pc (select a p q)) (inside : a+1 < d)
    (tag : Tuple s.mem a [v]) (input : Tuple s.mem src xs)
    (arm : if v = 0 then Block e d k src b free q xs ys t else Block e d k src b free p xs ys t) :
    ∃ out : File d, Runs e pc s (pc+(select a p q).length) out (t+2) ∧
      Tuple out.mem b ys ∧ Frame s.mem out.mem b k free := by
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

theorem branch_run {v : Nat} (order : src ≤ b) (low : b+k < free)
    (avail : free+k < d) (pos : 1 ≤ k)
    (hx : xs.length ≤ k) (test : Block e d k src free (above k free) g xs [v] t)
    (arm : if v = 0 then Block e d k src b free q xs ys u else Block e d k src b free p xs ys u) :
    Block e d k src b free (branch free g p q) xs ys (t+u+factor k) := by
  intro pc s here input
  unfold branch at here ⊢
  obtain ⟨f,check,tag,sf⟩ := test here.left input
  have xf := input.keep sf.keeps (by omega)
  obtain ⟨o,r,y,fo⟩ := select_run here.right (by omega) tag xf arm
  refine ⟨o,?_,y,fun j hj => (fo j hj).trans (sf.keeps j (by omega))⟩
  rw [List.length_append,← Nat.add_assoc]
  exact (check.trans r).mono (by unfold factor; omega)

theorem stop_run (hd : Fits e.n e.k d) (avail : b+k < d)
    (hy : (0::ys).length ≤ k) (body : Block e d k b b free p xs (0::ys) t) :
    Block e d k b b free (repeatBlock b p) xs ys (t+(6*k+2)) := by
  intro pc s here x
  dsimp only [repeatBlock] at here ⊢
  obtain ⟨a,r,tag,sa⟩ := body here.left x
  have value : read a.mem (b+1) = 0 := tag.data 0 (by simp)
  have len := hy
  rw [List.length_cons] at len
  have skip : Runs e (pc+p.length) a (pc+p.length+1+(dropBlock b b 1).length+1) a 1 :=
    Runs.one here.right.head (by simp [Instr.exec,Arg.get,value,Nat.add_assoc])
  obtain ⟨o,v,y,ao⟩ := drop_run hd here.right.tail.right.tail tag (.inl rfl) (by omega)
  have saved : Frame a.mem o.mem b k free := fun j hj =>
    ao j (by simp only [List.drop_succ_cons,List.drop_zero]; omega)
  refine ⟨o,?_,y,sa.trans saved⟩
  rw [List.length_append,List.length_cons,List.length_append,List.length_cons]
  rw [show pc + (p.length + ((dropBlock b b 1).length +
      ((dropBlock b b 1).length+1)+1)) = pc+p.length+1+(dropBlock b b 1).length+1+
      (dropBlock b b 1).length by omega]
  exact ((r.trans skip).trans v).mono
    (by simp only [List.drop_succ_cons,List.drop_zero]; omega)

theorem more_run (hd : Fits e.n e.k d) (avail : b+k < d)
    (hy : (1::ys).length ≤ k) (body : Block e d k b b free p xs (1::ys) t)
    (again : Block e d k b b free (repeatBlock b p) ys zs u) :
    Block e d k b b free (repeatBlock b p) xs zs (t+u+(6*k+2)) := by
  intro pc s here x
  have layout := here
  dsimp only [repeatBlock] at layout
  obtain ⟨a,r,tag,sa⟩ := body layout.left x
  have value : read a.mem (b+1) = 1 := tag.data 0 (by simp)
  have len := hy
  rw [List.length_cons] at len
  have go : Runs e (pc+p.length) a (pc+p.length+1) a 1 :=
    Runs.one layout.right.head (by simp [Instr.exec,Arg.get,value])
  obtain ⟨f,v,y,af⟩ := drop_run hd layout.right.tail.left tag (.inl rfl) (by omega)
  have back : Runs e (pc+p.length+1+(dropBlock b b 1).length) f pc f 1 :=
    Runs.one layout.right.tail.right.head (by simp [Instr.exec]; omega)
  obtain ⟨o,rest,z,fo⟩ := again here (s := f) y
  have saved : Frame a.mem f.mem b k free := fun j hj =>
    af j (by simp only [List.drop_succ_cons,List.drop_zero]; omega)
  exact ⟨o,((((r.trans go).trans v).trans back).trans rest).mono
    (by simp only [List.drop_succ_cons,List.drop_zero]; omega),
    z,(sa.trans saved).trans fo⟩

end Leftmost.RAM.VM
