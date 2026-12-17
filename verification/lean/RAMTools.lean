import RAMCalc

/-! Combinators for programming on bounded tuples. Every conclusion
constructs code in the finite instruction language of `RAMModel`. -/

namespace Leftmost.RAM
variable {I X : Type} {C : Ctx I} {v u : I → List Nat} {f g : I → Nat}
variable {P Q : I → Prop} [DecidablePred P] [DecidablePred Q]
variable {n k l x y : Nat} {xs ys : List Nat}

theorem Fits.down (h : Fits n k x) (le : y ≤ x) : Fits n k y := Nat.lt_of_le_of_lt le h

theorem Fits.lit (n x : Nat) : Fits n (x.log2+1) x := by
  by_cases h : x = 0
  · subst x; exact Nat.two_pow_pos _
  exact (Nat.log2_lt h).mp (by rw [Nat.mul_add, Nat.mul_one]; omega)

theorem Fits.add (ha : Fits n k x) (hb : Fits n l y) : Fits n (max k l + 1) (x+y) := by
  have a := ha.mono (Nat.le_max_left k l)
  have b := hb.mono (Nat.le_max_right k l)
  unfold Fits at *
  have eq : (max k l + 1)*(n.log2+1) = max k l*(n.log2+1)+1+n.log2 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [eq, Nat.pow_add, Nat.pow_succ]
  have := Nat.le_mul_of_pos_right (2^(max k l*(n.log2+1))*2) (Nat.two_pow_pos n.log2)
  omega

theorem Fits.mul (ha : Fits n k x) (hb : Fits n l y) : Fits n (k+l) (x*y) := by
  unfold Fits at *
  rw [Nat.add_mul, Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_of_lt ha))
    (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _))

theorem Bound.append (a : Bound n k xs) (b : Bound n l ys) : Bound n (k+l) (xs++ys) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add a.1 b.1, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with e | e
  · exact (a.2 _ e).mono (by omega)
  · exact (b.2 _ e).mono (by omega)

theorem Bound.one (h : Fits n k x) : Bound n (k+1) [x] := by
  refine ⟨by simp, fun y hy => ?_⟩
  rw [List.mem_singleton.mp hy]
  exact h.mono (by omega)

theorem Bound.cons (a : Fits n k x) (b : Bound n l xs) : Bound n (k+1+l) (x::xs) :=
  (Bound.one a).append b

theorem Bound.nil (n k : Nat) : Bound n k [] := by simp [Bound]

theorem Bound.take (h : Bound n k xs) (j : Nat) : Bound n k (xs.take j) :=
  ⟨by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) h.1,
   fun _ e => h.2 _ (List.mem_of_mem_take e)⟩

theorem Bound.drop (h : Bound n k xs) (j : Nat) : Bound n k (xs.drop j) :=
  ⟨by rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le _ _) h.1,
   fun _ e => h.2 _ (List.mem_of_mem_drop e)⟩

theorem Bound.head (h : Bound n k xs) : Fits n k (xs.headD 0) := by
  cases xs with
  | nil => exact Nat.two_pow_pos _
  | cons a tl => exact h.2 a (by simp)

def Shape.limit (s : Shape C v) := max s.count s.width

theorem Shape.bound (s : Shape C v) (i : I) (hi : C.ok i) :
    Bound (C.a i).n s.limit (v i) := by
  have h := s.check i hi
  exact ⟨Nat.le_trans h.1 (Nat.le_max_left _ _),fun x hx =>
    (h.2 x hx).mono (Nat.le_max_right _ _)⟩

def Shape.one (h : ∀ i, C.ok i → Fits (C.a i).n k (f i)) :
    Shape C (fun i => [f i]) :=
  ⟨1,k,fun i hi => ⟨Nat.le_refl _,fun _ hx => List.mem_singleton.mp hx ▸ h i hi⟩⟩

def Shape.append (a : Shape C u) (b : Shape C v) : Shape C (fun i => u i ++ v i) := by
  refine ⟨a.count+b.count,max a.width b.width,fun i hi => ⟨?_,?_⟩⟩
  · rw [List.length_append]
    exact Nat.add_le_add (a.check i hi).1 (b.check i hi).1
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ((a.check i hi).2 x h).mono (Nat.le_max_left _ _)
    · exact ((b.check i hi).2 x h).mono (Nat.le_max_right _ _)

def Can.congr (h : Can C v) (e : ∀ i, C.ok i → v i = u i) : Can C u := by
  obtain ⟨p,k,c,s,h⟩ := h
  exact ⟨p,k,c,⟨s.count,s.width,fun i hi => by rw [← e i hi]; exact s.check i hi⟩,
    fun i hi => by rw [← e i hi]; exact h i hi⟩

def Can.on (h : Can C v) (R : I → Prop) : Can (C.on R) v := by
  obtain ⟨p,k,c,s,h⟩ := h
  exact ⟨p,k,c,⟨s.count,s.width,fun i hi => s.check i hi.1⟩,fun i hi => h i hi.1⟩

def Can.bound (h : Can C v) : {k : Nat // ∀ i, C.ok i → Bound (C.a i).n k (v i)} :=
  ⟨h.result.limit,h.result.bound⟩

private theorem fee_plus {a b d r : Nat} (ha : a ≤ k*(d+1)) (hb : b ≤ l*(d+1))
    (h : k+l+1 ≤ r) : a+b+1 ≤ r*(d+1) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ h)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

def Can.input (C : Ctx I) : Can C C.arg := by
  refine ⟨.prim .id,C.bound.1,1,⟨C.count.1,C.bound.1,
    fun i hi => ⟨C.count.2 i hi,(C.bound.2 i hi).2⟩⟩,fun i hi => ?_⟩
  exact ⟨1,.prim (C.bound.2 i hi) (C.bound.2 i hi),by rw [Nat.one_mul]; omega⟩

def Can.append (ha : Can C u) (hb : Can C v) : Can C (fun i => u i ++ v i) := by
  obtain ⟨p,k,c,sa,hp⟩ := ha
  obtain ⟨q,l,d,sb,hq⟩ := hb
  let s := sa.append sb
  refine ⟨.fan p q,max (max k l) s.limit,c+d+1,s,fun i hi => ?_⟩
  obtain ⟨a,ra,ta⟩ := hp i hi
  obtain ⟨b,rb,tb⟩ := hq i hi
  exact ⟨_, .fan (ra.mono (by omega)) (rb.mono (by omega))
    ((s.bound i hi).mono (Nat.le_max_right _ _)), fee_plus ta tb (Nat.le_refl _)⟩

def Can.pipe (h : Can C v) (op : Prim) (s : Shape C u)
    (e : ∀ i, C.ok i → op.run (C.a i).w (C.a i).n (v i) = u i) : Can C u := by
  obtain ⟨p,k,c,_,hp⟩ := h
  refine ⟨.seq p (.prim op), max k s.limit,c+2,s,fun i hi => ?_⟩
  obtain ⟨a,ra,ta⟩ := hp i hi
  have out := (s.bound i hi).mono (Nat.le_max_right k _)
  rw [← e i hi] at out ⊢
  exact ⟨_, .seq (ra.mono (by omega)) (.prim (ra.bounds.2.mono (by omega)) out),
    fee_plus ta (l := 1) (by omega) (by omega)⟩

def Can.take (h : Can C v) (j : Nat) : Can C (fun i => (v i).take j) := by
  refine h.pipe (.take j) ?_ (fun _ _ => rfl)
  exact ⟨j,h.result.width,fun i hi => ⟨by rw [List.length_take]; exact Nat.min_le_left _ _,
    fun x hx => (h.result.check i hi).2 x (List.mem_of_mem_take hx)⟩⟩

def Can.drop (h : Can C v) (j : Nat) : Can C (fun i => (v i).drop j) := by
  refine h.pipe (.drop j) ?_ (fun _ _ => rfl)
  refine ⟨h.result.count-j,h.result.width,fun i hi => ⟨?_,?_⟩⟩
  · rw [List.length_drop]; exact Nat.sub_le_sub_right (h.result.check i hi).1 j
  · exact fun x hx => (h.result.check i hi).2 x (List.mem_of_mem_drop hx)

def Can.nil (C : Ctx I) : Can C (fun _ => []) :=
  ⟨.prim .nil,C.bound.1,1,⟨0,0,fun _ _ => Bound.nil _ 0⟩,fun i hi =>
    ⟨1,.prim (C.bound.2 i hi) (Bound.nil _ _),by rw [Nat.one_mul]; omega⟩⟩

def Can.cons (h : Num C f) (hs : Can C v) : Can C (fun i => f i :: v i) :=
  Can.append h hs

def Num.lit (C : Ctx I) (j : Nat) : Num C (fun _ => j) := by
  let s : Shape C (fun _ => [j]) := Shape.one (fun _ _ => Fits.lit _ j)
  exact ⟨.prim (.lit j),max C.bound.1 s.limit,1,s,fun i hi =>
    ⟨1,.prim ((C.bound.2 i hi).mono (Nat.le_max_left _ _))
      ((s.bound i hi).mono (Nat.le_max_right _ _)),by rw [Nat.one_mul]; omega⟩⟩

/-- A statically present register needs no zero fallback. -/
def Num.reg (C : Ctx I) (j : Nat) {f : I → Nat}
    (slot : ∀ i, ((C.arg i).drop j).take 1 = [f i]) : Num C f := by
  have out (i) (hi : C.ok i) : Bound (C.a i).n C.bound.1 [f i] :=
    slot i ▸ ((C.bound.2 i hi).drop j).take 1
  refine ⟨.seq (.prim (.drop j)) (.prim (.take 1)),C.bound.1,3,
    Shape.one (fun i hi => (out i hi).head),fun i hi => ?_⟩
  have input := C.bound.2 i hi
  have tail := input.drop j
  change ∃ t, Eval _ _ _ _ _ [f i] t ∧ _
  rw [← slot i]
  exact ⟨_,.seq (.prim input tail) (.prim tail (tail.take 1)),
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

/-- Use a semantic result bound in place of the generic syntactic bound
when passing a value to the next subprogram. The code is unchanged. -/
def Num.narrow (h : Num C f) (fits : ∀ i, C.ok i → Fits (C.a i).n k (f i)) :
    Num C f := {h with result := Shape.one fits}

def Num.on (h : Num C f) (R : I → Prop) : Num (C.on R) f := Can.on h R
def Num.congr (h : Num C f) (eq : ∀ i, C.ok i → f i = g i) : Num C g :=
  Can.congr h (fun i hi => by rw [eq i hi])
def Num.small (h : Num C f) : Small C f := by
  exact ⟨h.result.width,fun i hi => (h.result.check i hi).2 _ (.head _)⟩
def Num.cons (h : Num C f) (hs : Can C v) : Can C (fun i => f i :: v i) :=
  Can.cons h hs

/-- Project one field with a zero default. On a tuple of length at most
one, binary addition reads the first field (or zero) and adds zero.
No tuple copy or append is needed to provide the default. -/
def Can.get (h : Can C v) (j : Nat) : Num C (fun i => ((v i).drop j).headD 0) := by
  let pick := Code.seq (.prim (.drop j)) (.prim (.take 1))
  let read := Code.seq pick (.prim (.bin .add))
  have head (i) (hi : C.ok i) : Fits (C.a i).n h.result.width (((v i).drop j).headD 0) := by
    cases e : (v i).drop j with
    | nil => exact Nat.two_pow_pos _
    | cons a tl =>
      exact (h.result.check i hi).2 a (List.mem_of_mem_drop (by rw [e]; exact .head _))
  refine ⟨.seq h.code read, max h.k 1, h.ticks+6, Shape.one head, fun i hi => ?_⟩
  obtain ⟨t,run,fee⟩ := h.run i hi
  have r := run.mono (Nat.le_max_left h.k 1)
  have tail := r.bounds.2.drop j
  have one := tail.take 1
  have value : (Prim.bin .add).run (C.a i).w (C.a i).n (((v i).drop j).take 1) =
      [((v i).drop j).headD 0] := by cases (v i).drop j <;> rfl
  have out : Bound (C.a i).n (max h.k 1) [((v i).drop j).headD 0] :=
    ⟨Nat.le_max_right _ _, fun _ hx => List.mem_singleton.mp hx ▸ tail.head⟩
  rw [← value] at out ⊢
  refine ⟨_, .seq r (.seq (.seq (.prim r.bounds.2 tail) (.prim tail one)) (.prim one out)), ?_⟩
  rw [Nat.add_mul]
  omega

def Small.down (h : Small C f) (le : ∀ i, C.ok i → g i ≤ f i) : Small C g := by
  obtain ⟨k,b⟩ := h
  exact ⟨k,fun i hi => (b i hi).down (le i hi)⟩

def Small.add (a : Small C f) (b : Small C g) : Small C (fun i => f i + g i) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨l,j⟩ := b
  exact ⟨_,fun i hi => (h i hi).add (j i hi)⟩

def Small.mul (a : Small C f) (b : Small C g) : Small C (fun i => f i * g i) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨l,j⟩ := b
  exact ⟨_,fun i hi => (h i hi).mul (j i hi)⟩

def Num.bin {z : I → Nat} (a : Num C f) (b : Num C g) (op : Bin)
    (safe : Small C z) (e : ∀ i, C.ok i → op.run (C.a i).w (C.a i).n (f i) (g i) = z i) :
    Num C z := by
  obtain ⟨k,h⟩ := safe
  exact (a.cons b).pipe (.bin op) (Shape.one h)
    (fun i hi => congrArg (fun x => [x]) (e i hi))

def Num.add (a : Num C f) (b : Num C g) : Num C (fun i => f i + g i) :=
  a.bin b .add (a.small.add b.small) (fun _ _ => rfl)

def Num.mul (a : Num C f) (b : Num C g) : Num C (fun i => f i * g i) :=
  a.bin b .mul (a.small.mul b.small) (fun _ _ => rfl)

def Num.sub (a : Num C f) (b : Num C g) : Num C (fun i => f i - g i) :=
  a.bin b .sub (a.small.down (fun _ _ => Nat.sub_le _ _)) (fun _ _ => rfl)

def Num.div (a : Num C f) (b : Num C g) : Num C (fun i => f i / g i) :=
  a.bin b .div (a.small.down (fun _ _ => Nat.div_le_self _ _)) (fun _ _ => rfl)

def Num.mod (a : Num C f) (b : Num C g) : Num C (fun i => f i % g i) :=
  a.bin b .mod (a.small.down (fun _ _ => Nat.mod_le _ _)) (fun _ _ => rfl)

def Num.min (a : Num C f) (b : Num C g) : Num C (fun i => Min.min (f i) (g i)) :=
  a.bin b .min (a.small.down (fun _ _ => Nat.min_le_left _ _)) (fun _ _ => rfl)

def Num.max (a : Num C f) (b : Num C g) : Num C (fun i => Max.max (f i) (g i)) :=
  a.bin b .max ((a.small.add b.small).down (fun _ _ => by omega)) (fun _ _ => rfl)

def Num.shr (a : Num C f) (b : Num C g) : Num C (fun i => f i >>> g i) :=
  a.bin b .shr (a.small.down (fun _ _ => by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..))
    (fun _ _ => rfl)

def Num.shl (a : Num C f) (b : Num C g) (h : Small C (fun i => f i <<< g i)) :
    Num C (fun i => f i <<< g i) := a.bin b .shl h (fun _ _ => rfl)

def Num.band (a : Num C f) (b : Num C g) : Num C (fun i => f i &&& g i) :=
  a.bin b .band (b.small.down (fun _ _ => Nat.and_le_right)) (fun _ _ => rfl)

def Small.flag (C : Ctx I) (P : I → Prop) [DecidablePred P] :
    Small C (fun i => if P i then 1 else 0) :=
  (Num.lit C 1).small.down (fun _ _ => by split <;> decide)

def Num.eq (a : Num C f) (b : Num C g) : Test C (fun i => f i = g i) :=
  a.bin b .eq (Small.flag ..) (fun _ _ => rfl)

def Num.lt (a : Num C f) (b : Num C g) : Test C (fun i => f i < g i) :=
  a.bin b .lt (Small.flag ..) (fun _ _ => rfl)

def Num.le (a : Num C f) (b : Num C g) : Test C (fun i => f i ≤ g i) :=
  a.bin b .le (Small.flag ..) (fun _ _ => rfl)

def Num.sym (a : Num C f) (b : Num C g) :
    Test C (fun i => (C.a i).w (f i) = (C.a i).w (g i)) := by
  apply a.bin b .sym (Small.flag ..)
  intro i _
  simp only [Bin.run, (C.a i).pad]

def Test.congr (h : Test C P) (eq : ∀ i, C.ok i → (P i ↔ Q i)) : Test C Q :=
  Num.congr h (fun i hi => by simp only [eq i hi])

def Test.on (h : Test C P) (R : I → Prop) : Test (C.on R) P := Num.on h R

def Test.and (a : Test C P) (b : Test C Q) : Test C (fun i => P i ∧ Q i) :=
  Num.congr (Num.min a b) (fun i _ => by by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp,hq])

def Test.or (a : Test C P) (b : Test C Q) : Test C (fun i => P i ∨ Q i) :=
  Num.congr (Num.max a b) (fun i _ => by by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp,hq])

def Test.not (a : Test C P) : Test C (fun i => ¬P i) :=
  Num.congr (Num.sub (Num.lit C 1) a) (fun i _ => by by_cases hp : P i <;> simp [hp])


def Can.ite (g : Test C P) (yes : Can (C.on P) v) (no : Can (C.on (fun i => ¬P i)) u) :
    Can C (fun i => if P i then v i else u i) := by
  obtain ⟨pg,kg,cg,_,hg⟩ := g
  obtain ⟨py,ky,cy,sy,hy⟩ := yes
  obtain ⟨pn,kn,cn,sn,hn⟩ := no
  let shape : Shape C (fun i => if P i then v i else u i) := by
    refine ⟨max sy.count sn.count,max sy.width sn.width,fun i hi => ?_⟩
    by_cases hh : P i
    · have r := sy.check i ⟨hi,hh⟩
      rw [ite_eq_left hh]
      exact ⟨Nat.le_trans r.1 (Nat.le_max_left _ _),fun x hx =>
        (r.2 x hx).mono (Nat.le_max_left _ _)⟩
    · have r := sn.check i ⟨hi,hh⟩
      rw [ite_eq_right hh]
      exact ⟨Nat.le_trans r.1 (Nat.le_max_right _ _),fun x hx =>
        (r.2 x hx).mono (Nat.le_max_right _ _)⟩
  refine ⟨.cond pg py pn,max kg (max ky kn),cg+max cy cn+1,shape,fun i hi => ?_⟩
  obtain ⟨t,r,b⟩ := hg i hi
  dsimp only at r ⊢
  by_cases hp : P i
  · obtain ⟨_,s,c⟩ := hy i ⟨hi,hp⟩
    rw [ite_eq_left hp] at r ⊢
    exact ⟨_,.yes (r.mono (by omega)) (s.mono (by omega)),fee_plus b c (by omega)⟩
  · obtain ⟨_,s,c⟩ := hn i ⟨hi,hp⟩
    rw [ite_eq_right hp] at r ⊢
    exact ⟨_,.no (r.mono (by omega)) (s.mono (by omega)),fee_plus b c (by omega)⟩

def Can.branch (g : Test C P) (yes : Can (C.on P) v) (no : Can (C.on (fun i => ¬P i)) v) :
    Can C v :=
  (Can.ite g yes no).congr (fun _ _ => by simp)

def Num.ite (t : Test C P) (yes : Num (C.on P) f) (no : Num (C.on (fun i => ¬P i)) g) :
    Num C (fun i => if P i then f i else g i) :=
  (Can.ite t yes no).congr (fun _ _ => by dsimp only; split <;> rfl)

def Num.branch (t : Test C P) (yes : Num (C.on P) f) (no : Num (C.on (fun i => ¬P i)) f) :
    Num C f := Can.branch t yes no

def Pay.of_le (h : ∀ i, C.ok i → f i ≤ C.budget i) : Pay C f :=
  ⟨1, fun i hi => by rw [Nat.one_mul]; exact Nat.le_succ_of_le (h i hi)⟩

def Pay.lit (C : Ctx I) (j : Nat) : Pay C (fun _ => j) :=
  ⟨j,fun _ _ => Nat.le_mul_of_pos_right _ (by omega)⟩

def Pay.on (h : Pay C f) (R : I → Prop) : Pay (C.on R) f := by
  obtain ⟨k,b⟩ := h
  exact ⟨k,fun i hi => b i hi.1⟩

def Pay.down (h : Pay C f) (le : ∀ i, C.ok i → g i ≤ f i) : Pay C g := by
  obtain ⟨k,b⟩ := h
  exact ⟨k,fun i hi => Nat.le_trans (le i hi) (b i hi)⟩

def Pay.add (a : Pay C f) (b : Pay C g) : Pay C (fun i => f i + g i) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨l,j⟩ := b
  exact ⟨k+l,fun i hi => by rw [Nat.add_mul]; exact Nat.add_le_add (h i hi) (j i hi)⟩

variable {args : X → List Nat} {pre : Tape → X → Prop}
  {out : Tape → X → List Nat} {cost pot fee : Tape → X → Nat}
  {step : Tape → X → Sum (List Nat) X}

def Impl.call (h : Impl args pre out cost) (x : I → X) (ins : Can C (fun i => args (x i)))
    (valid : ∀ i, C.ok i → pre (C.a i) (x i))
    (pay : Pay C (fun i => cost (C.a i) (x i))) :
    Can C (fun i => out (C.a i) (x i)) := by
  obtain ⟨p,k,cp,src,hp⟩ := ins
  obtain ⟨q,l,cq,sq,hq⟩ := h src.limit
  obtain ⟨d,hd⟩ := pay
  have ready (i) (hi : C.ok i) : (context args pre cost src.limit).ok (C.a i,x i) :=
    ⟨valid i hi,src.bound i hi⟩
  refine ⟨.seq p q,max k l,cp+cq*(d+1)+1,
    ⟨sq.count,sq.width,fun i hi => sq.check _ (ready i hi)⟩,fun i hi => ?_⟩
  obtain ⟨_,r,b⟩ := hp i hi
  obtain ⟨u,s,c⟩ := hq (C.a i,x i) (ready i hi)
  have e : u ≤ cq*(d+1)*(C.budget i+1) := by
    rw [Nat.mul_assoc]
    apply Nat.le_trans c
    apply Nat.mul_le_mul_left
    change cost (C.a i) (x i) + 1 ≤ _
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hd i hi) (by omega)
  exact ⟨_, .seq (r.mono (by omega)) (s.mono (by omega)),fee_plus b e (by omega)⟩


private theorem repeat_bound {k a b u t v : Nat} (ht : t ≤ k*(a+1))
    (hu : u ≤ (k+1)*(b+1)) (hv : b+a+1 ≤ v) : t+u+1 ≤ (k+1)*(v+1) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left (k+1) (Nat.succ_le_succ hv))
  rw [show (b+a+1).succ = b+1+(a+1) by omega, Nat.mul_add, Nat.succ_mul k (a+1)]
  omega

def Impl.loop (bounded : {k : Nat // ∀ a x, pre a x → Bound a.n k (args x)})
    (law : Law pre out pot fee step)
    (body : Impl args pre (fun a x => tag args (step a x)) fee) : Impl args pre out pot := by
  obtain ⟨s,bs⟩ := bounded
  obtain ⟨p,k,c,shape,hp⟩ := body s
  suffices good : ∀ a x, pre a x → ∃ t,
      (Eval a.w a.n k (.loop p) (args x) (out a x) t ∧ t ≤ (c+1)*(pot a x+1)) ∧
      (out a x).length ≤ shape.count-1 ∧ ∀ z ∈ out a x, Fits a.n shape.width z by
    intro l
    refine ⟨.loop p,k,c+1,⟨shape.count-1,shape.width,?_⟩,?_⟩
    · intro i hi
      obtain ⟨_,_,bound⟩ := good i.1 i.2 hi.1
      exact bound
    · intro i hi
      obtain ⟨t,run,_⟩ := good i.1 i.2 hi.1
      exact ⟨t,run⟩
  intro a x hx
  generalize he : pot a x = m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    obtain ⟨t,r,b⟩ := hp (a,x) ⟨hx,bs a x hx⟩
    change Eval a.w a.n k p (args x) (tag args (step a x)) t at r
    change t ≤ c * (fee a x + 1) at b
    have hl := law a x hx
    cases e : step a x with
    | inl ys =>
      rw [e] at r hl
      obtain ⟨eq,le⟩ := hl
      subst ys
      have info := shape.check (a,x) ⟨hx,bs a x hx⟩
      change (tag args (step a x)).length ≤ shape.count ∧
        ∀ z ∈ tag args (step a x), Fits a.n shape.width z at info
      rw [e] at info
      have len : (out a x).length + 1 ≤ shape.count := info.1
      refine ⟨_,⟨.stop r,?_⟩,by omega,fun z hz => info.2 z (.tail _ hz)⟩
      have hcost : t ≤ c*(pot a x+1) := Nat.le_trans b (Nat.mul_le_mul_left c (Nat.succ_le_succ le))
      rw [Nat.succ_mul]
      subst m
      omega
    | inr y =>
      rw [e] at r hl
      obtain ⟨hy,eq,le⟩ := hl
      obtain ⟨_,⟨ry,by'⟩,shapeY⟩ := ih (pot a y) (by omega) y hy rfl
      rw [← eq]
      exact ⟨_,⟨.next r ry,repeat_bound b by' (by omega)⟩,shapeY⟩

end Leftmost.RAM
