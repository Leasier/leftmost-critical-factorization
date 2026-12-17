import RAMPackGrid
import RAMPackSlot

/-!
# Refreshing a prefix of the packed table

The loop retains the original table for reads. Its accumulator starts
with the unchanged high bits, and grows by one thirty-bit field per
iteration. An invariant bounds it by the available number of high bits,
so the whole accumulator stays within 240 index words.
-/

namespace Leftmost.RAM

namespace Pass

structure State where
  x : Refresh
  left : Nat
  acc : Nat

def args (s : State) := s.left :: s.acc :: s.x.args
def pre (k : Nat) (a : Tape) (s : State) :=
  Refresh.pre a s.x ∧ Bound a.n k s.x.args ∧ s.left ≤ s.x.size ∧
    s.acc < 2^(30*(capacity a.n-s.left))
def out (_ : Tape) (s : State) := [packLoop s.x.entries s.left s.acc]
def pot (_ : Tape) (s : State) := s.left
def fee (_ : Tape) (_ : State) := 0

def step (_ : Tape) (s : State) : Sum (List Nat) State :=
  if s.left = 0 then .inl [s.acc]
  else
    let m := s.left-1
    .inr ⟨s.x,m,(s.x.entries m).encode + (s.acc <<< 30)⟩

private theorem arity (x : Refresh) : x.args.length = 13 := by
  unfold Refresh.args
  cases x.push <;> cases x.put <;> rfl

private theorem small_index {n j : Nat} (h : j ≤ capacity n) : Fits n 6 j :=
  ((Fits.lit n 8).mul ((Fits.size n).add (Fits.lit n 1))).down
    (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log2_le_self _))))

def bounded (k : Nat) : {j : Nat // ∀ a s, pre k a s → Bound a.n j (args s)} := by
  refine ⟨max 240 k, fun a s h => ?_⟩
  have size : Fits a.n k s.x.size := (h.2.1.drop 4).head
  have acc : Fits a.n 240 s.acc := Nat.lt_of_lt_of_le h.2.2.2
    (Nat.pow_le_pow_right (by decide) (by unfold capacity; omega))
  refine ⟨by rw [args, List.length_cons, List.length_cons, arity]; omega, ?_⟩
  intro z hz
  simp only [args,List.mem_cons] at hz
  rcases hz with rfl | rfl | hz
  · exact (size.down h.2.2.1).mono (by omega)
  · exact acc.mono (by omega)
  · exact (h.2.1.2 _ hz).mono (by omega)

theorem high {a : Tape} {x : Refresh} (h : Refresh.pre a x) :
    x.table >>> (30*x.size) < 2^(30*(capacity a.n-x.size)) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have := h.2.1
  rw [show 30*(capacity a.n-x.size)+30*x.size = 30*capacity a.n by omega]
  exact h.1

theorem grow {m cap acc v : Nat} (room : m+1 ≤ cap) (field : v < 2^30)
    (small : acc < 2^(30*(cap-(m+1)))) :
    v + (acc <<< 30) < 2^(30*(cap-m)) := by
  rw [Nat.shiftLeft_eq, show 30*(cap-m) = 30*(cap-(m+1))+30 by omega, Nat.pow_add]
  have h := Nat.mul_le_mul_right (2^30) (Nat.succ_le_of_lt small)
  rw [Nat.succ_mul] at h
  omega

theorem law (k : Nat) : Law (pre k) out pot fee step := by
  rintro a ⟨x,_|m,acc⟩ h
  · simp [step, out, pot, fee, packLoop]
  obtain ⟨valid,input,len,small⟩ := h
  have bits := Slot.encode_lt (valid.2.2 m len)
  simp only [step, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  exact ⟨⟨valid,input,Nat.le_of_succ_le len,grow (Nat.le_trans len valid.2.1) bits small⟩,
    rfl, Nat.le_refl _⟩

/-- On an active iteration the shifted accumulator and the new field
fit together in the space already reserved for the packed table. -/
private theorem next_fits {k : Nat} {a : Tape} {s : State} (h : pre k a s) (nz : s.left ≠ 0) :
    Fits a.n 240 ((s.x.entries (s.left-1)).encode + (s.acc <<< 30)) := by
  obtain ⟨valid,_,len,small⟩ := h
  have field := Slot.encode_lt (valid.2.2 (s.left-1) (by omega))
  have room := Nat.le_trans len valid.2.1
  rw [show s.left = s.left-1+1 by omega] at small room
  exact Nat.lt_of_lt_of_le (grow room field small)
    (Nat.pow_le_pow_right (by decide) (by unfold capacity; omega))

def body (k : Nat) : Impl args (pre k) (fun a s => tag args (step a s)) fee := by
  intro j
  let C := context args (pre k) fee j
  have m : Num C (fun i => i.2.left) := Num.reg C 0 (fun _ => rfl)
  have acc : Num C (fun i => i.2.acc) := Num.reg C 1 (fun _ => rfl)
  have m := m.narrow (k := 6) (fun i hi =>
    small_index (Nat.le_trans hi.1.2.2.1 hi.1.1.2.1))
  have data : Can C (fun i => i.2.x.args) :=
    ((Can.input C).drop 2).sized 13 (fun i => arity i.2.x)
  have zero := Num.lit C 0
  have one := Num.lit C 1
  have index := m.sub one
  let more := fun i : Tape × State => i.2.left ≠ 0
  let D := C.on more
  have bits := Refresh.changed (C := D) (fun i => i.2.x) (data.on more) (index.on more)
    (fun i hi => by
      have nz : i.2.left ≠ 0 := hi.2
      have len := hi.1.1.2.2.1
      exact hi.1.1.1.2.2 _ (by omega))
  have bound (i) (hi : D.ok i) := next_fits (k := k) (s := i.2) (a := i.1) hi.1.1 hi.2
  have shifted := (acc.on more).shl (Num.lit D 30)
    ⟨240,fun i hi => (bound i hi).down (Nat.le_add_left _ _)⟩
  have updated : Num D (fun i => (i.2.x.entries (i.2.left-1)).encode + (i.2.acc <<< 30)) :=
    bits.bin shifted .add ⟨240,bound⟩ (fun _ _ => rfl)
  have next := (one.on more).cons ((index.on more).cons (updated.cons (data.on more)))
  have stop := zero.cons acc
  refine Can.congr (Can.ite (m.eq zero) (stop.on _) next) ?_
  intro i _
  simp only [step]
  split <;> rfl

def impl (k : Nat) : Impl args (pre k) out pot := Impl.loop (bounded k) (law k) (body k)

end Pass

def refresh_impl : RefreshImpl := by
  intro k
  let C := context Refresh.args Refresh.pre (fun _ x => x.size) k
  have table : Num C (fun i => i.2.table) := Num.reg C 0 (fun _ => rfl)
  have size : Num C (fun i => i.2.size) := Num.reg C 4 (fun _ => rfl)
  have size := size.narrow (k := 6) (fun _ h => Pass.small_index h.1.2.1)
  have fields := (Can.input C).sized 13 (fun i => Pass.arity i.2)
  have acc := table.shr ((Num.lit C 30).mul size)
  exact (Pass.impl k).call (C := C)
    (fun i => ⟨i.2,i.2.size,i.2.table >>> (30*i.2.size)⟩)
    (size.cons (acc.cons fields))
    (fun _ h => ⟨h.1,h.2,Nat.le_refl _,Pass.high h.1⟩)
    (Pay.of_le (fun _ _ => Nat.le_refl _))

end Leftmost.RAM
