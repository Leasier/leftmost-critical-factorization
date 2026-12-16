import RAMQuerySeek

/-!
# Direct comparisons and periodic extensions

All four scans use the same first-match loop. In particular, `extend`
charges the distance actually traversed, including when the very first
comparison fails.
-/

namespace Leftmost.RAM

open Window PrimitiveOps

private def triple {pre : Tape → Query3 → Prop} {out : Tape → Query3 → List Nat}
    {cost : Tape → Query3 → Nat}
    (h : ∀ C : Ctx (Tape × Query3), Num C (fun i => i.2.1) → Num C (fun i => i.2.2.1) →
      Num C (fun i => i.2.2.2) → (∀ i, C.ok i → pre (C.a i) i.2) →
      (∀ i, cost (C.a i) i.2 = C.budget i) → Can C (fun i => out (C.a i) i.2)) :
    Impl queryArgs pre out cost := by
  intro k
  let C := context queryArgs pre cost k
  exact h C (Num.reg C 0 (fun _ => rfl)) (Num.reg C 1 (fun _ => rfl))
    (Num.reg C 2 (fun _ => rfl)) (fun _ hi => hi.1) (fun _ => rfl)

def rightEnd_impl : RightEndImpl := by
  apply triple
  intro C r b d ok fee
  refine Can.scan d (fun t i j => t.w (j - i.2.2.2) ≠ t.w j) ?_
    b (r.sub b) ?_ (Pay.of_le (fun i _ => Nat.le_of_eq (fee i)))
  · intro J D x j kept pos
    exact ((pos.sub (kept.get 0)).sym pos).not
  · intro i hi
    obtain ⟨_, _, _⟩ := ok i hi
    omega

def leftEnd_impl : LeftEndImpl := by
  apply triple
  intro C l a d ok fee
  refine a.sub (Can.scan (a.cons d)
    (fun t i j => t.w (i.2.2.1 - 1 - j) ≠ t.w (i.2.2.1 - 1 - j + i.2.2.2))
    ?_ (Num.lit C 0) (a.sub l) ?_ (Pay.of_le (fun i _ => Nat.le_of_eq (fee i))))
  · intro J D x j kept pos
    have atIndex := ((kept.get 0).sub (Num.lit D 1)).sub pos
    exact (atIndex.sym (atIndex.add (kept.get 1))).not
  · intro i hi
    obtain ⟨_, _⟩ := ok i hi
    omega

def testSame_impl : TestSameImpl := by
  apply triple
  intro C a b h ok fee
  have scan := Can.scan (a.cons b)
    (fun t i j => t.w (i.2.1 + j) ≠ t.w (i.2.2.1 + j))
    (by
      intro J D x j kept pos
      exact (((kept.get 0).add pos).sym ((kept.get 1).add pos)).not)
    (Num.lit C 0) h
    (by
      intro i hi
      obtain ⟨_, _⟩ := ok i hi
      omega)
    (Pay.of_le (fun i _ => Nat.le_of_eq (fee i)))
  exact Test.congr (scan.eq h) (fun _ _ => by simp only [testSame, decide_eq_true_eq])

def extend_impl : ExtendImpl := by
  apply triple
  intro C n i d ok fee
  refine Can.search d (fun t x j => t.w j ≠ t.w (j + x.2.2.2))
    ?_ i ((n.sub d).sub i) ?_ (Pay.of_le (fun x _ => Nat.le_of_eq (fee x)))
  · intro J D x j kept pos
    exact (pos.sym (pos.add (kept.get 0))).not
  · intro x hx
    obtain ⟨_, _⟩ := ok x hx
    omega

/-- The capped direct comparison in the repeated-prefix calculation. -/
def direct_num {I : Type} {C : Ctx I} {n x H : I → Nat}
    (size : Num C n) (start : Num C x) (cap : Num C H)
    (valid : ∀ i, C.ok i → n i = (C.a i).n)
    (pay : Pay C (fun i => min (H i) (n i - x i))) :
    Num C (fun i => (direct (C.a i).w (n i) (x i) (H i)).value) := by
  refine Can.scan start (fun t i j => t.w j ≠ t.w (x i + j))
    ?_ (Num.lit C 0) (cap.min (size.sub start)) ?_ pay
  · intro J D y j kept pos
    exact (pos.sym ((kept.get 0).add pos)).not
  · intro i hi
    have := valid i hi
    omega

end Leftmost.RAM
