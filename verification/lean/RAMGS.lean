import RAMGSScan

/-!
# A bounded word program for `PrimitiveOps.probe`

Preparation starts with the empty pattern state. The text scan starts
with the resulting split and an empty summary. Both loop potentials are
paid by the raw stream cost, which is covered by the normalized probe
charge. Their work counters are proof indices and never enter the code.
-/

namespace Leftmost.RAM

open Window PrimitiveOps GS

namespace GSImpl

def prepare (q : Query) : Prep := ⟨q,0,0,0,q.h+1⟩

def search (a : Tape) (q : Query) : Scan :=
  let b := parse a.w q.p q.h
  ⟨q,b.value,⟨q.lo,0⟩,.empty,b.work,q.hi-q.lo⟩

theorem covers (a : Tape) (q : Query) :
    Prep.pot a (prepare q) ≤ 26*(probe a.w q.p q.h q.lo q.hi).work ∧
    Scan.pot a (search a q) ≤ 26*(probe a.w q.p q.h q.lo q.hi).work := by
  have setup := Scan.work a q.p q.h q.hi (parse a.w q.p q.h).value ⟨q.lo,0⟩ .empty
    (parse a.w q.p q.h).work (q.hi-q.lo)
  change (parse a.w q.p q.h).work ≤ (stream a.w q.p q.h q.lo q.hi pushHit .empty).work at setup
  obtain ⟨_,_,_,bound⟩ := probe_covers a.w q.p q.h q.lo q.hi
  change (parse a.w q.p q.h).work - 0 ≤ _ ∧
    (stream a.w q.p q.h q.lo q.hi pushHit .empty).work - (parse a.w q.p q.h).work ≤ _
  omega

def program {I : Type} {C : Ctx I} (q : I → Query)
    (p : Num C (fun i => (q i).p)) (n : Num C (fun i => (q i).h))
    (lo : Num C (fun i => (q i).lo)) (hi : Num C (fun i => (q i).hi))
    (ok : ∀ i, C.ok i → TimedScan.QueryFits (C.a i).w (C.a i).n
      (q i).p (q i).h (q i).lo (q i).hi)
    (fee : ∀ i, (probe (C.a i).w (q i).p (q i).h (q i).lo (q i).hi).work = C.budget i) :
    Can C (fun i => summary (probe (C.a i).w (q i).p (q i).h (q i).lo (q i).hi).value) := by
  have zero := Num.lit C 0
  have one := Num.lit C 1
  have split := Prep.impl.call (C := C) (fun i => prepare (q i))
    (p.cons (n.cons (zero.cons (zero.cons (n.add one)))))
    (fun i h => ⟨ok i h, Reach.prepare⟩)
    ⟨26,fun i _ => by
      rw [← fee i]
      exact Nat.le_trans (covers (C.a i) (q i)).1 (Nat.mul_le_mul_left 26 (Nat.le_succ _))⟩
  have first := (p.cons (n.cons hi)).append split
  have rest := lo.cons (zero.cons (hi.sub lo))
  have blank := zero.cons (zero.cons (zero.cons zero))
  exact Scan.impl.call (C := C) (fun i => search (C.a i) (q i))
    ((first.append rest).append blank)
    (fun i h => ⟨ok i h, Reach.search⟩)
    ⟨26,fun i _ => by
      rw [← fee i]
      exact Nat.le_trans (covers (C.a i) (q i)).2 (Nat.mul_le_mul_left 26 (Nat.le_succ _))⟩

end GSImpl

def probe_impl : ProbeImpl := by
  intro k
  exact GSImpl.program (fun i : Tape × Request => ⟨i.2.1,i.2.2.1,i.2.2.2.1,i.2.2.2.2⟩)
    (Num.reg _ 0 (fun _ => rfl)) (Num.reg _ 1 (fun _ => rfl))
    (Num.reg _ 2 (fun _ => rfl)) (Num.reg _ 3 (fun _ => rfl))
    (fun _ h => h.1) (fun _ => rfl)

end Leftmost.RAM
