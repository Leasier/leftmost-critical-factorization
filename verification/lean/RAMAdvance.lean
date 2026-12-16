import RAMSource

/-!
# The jump, pending endpoint and translated certificate

Tests on tags precede the consultations of the candidate table. The jump
checks both coordinates against a reconstructed pair. The new target is
created only for a legal source and a successful rank lookup.
-/
namespace Leftmost.RAM

variable {I : Type} {C : Ctx I} {n pos d table H q : I → Nat}
  {pair : I → Option (Nat × Nat)}

def Num.quantum (a : Num C d) : Num C (fun i => Leftmost.quantum (d i)) :=
  (Num.lit C 1).max (a.div (Num.lit C 1024))

def Can.hit (v : Can C (fun i => optionalPair (pair i))) (weight : Num C d) (e : Num C H) :
    Test C (fun i => pair i = some (d i,H i)) := by
  refine v.save 3 (fun _ => optionalPair_length _) ?_
  intro D result old
  have tag := (result.get 0).eq (Num.lit D 1)
  apply Test.congr (tag.and (((result.get 1).eq (old weight)).and ((result.get 2).eq (old e))))
  intro i _
  cases pair i with
  | none => simp [optionalPair]
  | some p => cases p; simp [optionalPair]

def Num.jump (read : ReadPairImpl) (size : Num C n) (weight : Num C d)
    (e : Num C H) (cut : Num C pos) (bits : Num C table)
    (hn : ∀ i, C.ok i → n i = (C.a i).n)
    (hd : ∀ i, C.ok i → 0 < d i ∧ d i ≤ (C.a i).n) (pay : Pay C d) :
    Num C (fun i => Leftmost.jump (C.a i).w (n i) (d i) (H i) (pos i)
      (readSlot (table i) (Leftmost.bucket (d i))).saved) := by
  have o := Num.lit C 1
  have j := weight.bucket pay
  have recd := bits.saved j
  have L := weight.scale pay
  have cell := e.div L
  have le : ∀ i, C.ok i → Leftmost.bandScale (Leftmost.bucket (d i)) ≤ d i := by
    intro i hi
    have hp := (hd i hi).1
    rw [bandScale_bucket hp]
    exact scale_le hp
  have lookup := Can.decode read size j cell (recd.get 1) hn
    (fun i hi => Nat.le_trans (le i hi) (hd i hi).2) (pay.down le)
  have found := lookup.hit weight e
  have dist := o.max ((recd.get 3).mul weight.quantum)
  have jumpIf := Num.ite found (dist.on _) (o.on _)
  have ready := (o.lt weight).and (((cut.div L).add (recd.get 2)).eq cell)
  have test := Num.ite ready (jumpIf.on _) (o.on _)
  apply Num.congr (Num.ite ((recd.get 0).eq o) (test.on _) (o.on _))
  intro i _
  simp only [Leftmost.jump]
  cases (readSlot (table i) (Leftmost.bucket (d i))).saved <;> rfl

/-- Decode a rank once and insert it between two fixed register tuples. -/
def Can.withRank {r : I → Option Nat} {front back blank : I → List Nat}
    (run : Can C (fun i => optionalRank (r i)))
    (pre : Can C front) (post : Can C back) (empty : Can C blank) :
    Can C (fun i => match r i with
      | none => blank i
      | some j => front i ++ (j :: back i)) := by
  refine run.save 2 (fun _ => optionalRank_length _) ?_
  intro D fields old
  have full := (old pre).append ((fields.get 1).cons (old post))
  apply Can.congr (Can.ite ((fields.get 0).eq (Num.lit D 1)) (full.on _) ((old empty).on _))
  intro i _
  cases r i <;> rfl

def Can.push (rank : RankCallImpl) (size : Num C n) (weight : Num C d) (e : Num C H)
    (hn : ∀ i, C.ok i → n i = (C.a i).n)
    (hd : ∀ i, C.ok i → 0 < d i ∧ d i ≤ (C.a i).n) (pay : Pay C d) :
    Can C (fun i => pending (pushPending (C.a i).w (n i) (d i) (H i))) := by
  have o := Num.lit C 1
  have r := Can.rank rank size weight e hn hd pay
  have residue := (e.div (weight.scale pay)).mod (Num.lit C 4)
  have empty : Can C (fun _ => pending none) := Can.noPair C
  have choice := r.withRank o residue empty
  apply Can.congr (Can.ite (o.lt weight) (choice.on _) (empty.on _))
  intro i _
  simp only [pushPending,record]
  split
  · cases rankOf (C.a i).w (n i) (d i) (H i) <;> rfl
  · rfl

def Can.noFresh (C : Ctx I) : Can C (fun _ => fresh none) :=
  let z := Num.lit C 0
  z.cons (z.cons (z.cons (z.cons z)))

def Num.target (g : Num C pos) (e : Num C H) (weight : Num C d) :
    Num C (fun i => Leftmost.target (pos i) (H i) (d i)) :=
  g.add ((((e.sub g).div weight).add (Num.lit C 1)).mul weight)

variable {a G : I → Nat}

def Can.create (rank : RankCallImpl) (size : Num C n) (cut : Num C pos)
    (weight : Num C d) (e : Num C H) (dest : Num C q) (w : Num C a) (g : Num C G)
    (hn : ∀ i, C.ok i → n i = (C.a i).n)
    (ha : ∀ i, C.ok i → 0 < a i ∧ a i ≤ (C.a i).n) (pay : Pay C a) :
    Can C (fun i => fresh (install (C.a i).w (n i) (pos i) (d i) (H i) (q i)
      (some (a i,G i)))) := by
  have j := g.target e weight
  have legal := (dest.le j).and ((j.add w).le (e.add weight))
  have r := Can.rank rank size w j hn ha pay
  have o := Num.lit C 1
  have L := w.scale pay
  have shift := (j.div L).sub (dest.div L)
  have units := (cut.sub g).div w.quantum
  have choice := r.withRank (o.cons (w.bucket pay)) (shift.cons units) (Can.noFresh _)
  apply Can.congr (Can.ite legal (choice.on _) (Can.noFresh _))
  intro i _
  simp only [install,makeTarget]
  split
  · cases rankOf (C.a i).w (n i) (a i) (target (G i) (H i) (d i)) <;> rfl
  · rfl

def Can.install (rank : RankCallImpl) (size : Num C n) (cut : Num C pos)
    (weight : Num C d) (e : Num C H) (dest : Num C q)
    (src : Can C (fun i => optionalPair (pair i)))
    (hn : ∀ i, C.ok i → n i = (C.a i).n)
    (hd : ∀ i, C.ok i → d i ≤ (C.a i).n)
    (sourceOK : ∀ i, C.ok i → ∀ a G, pair i = some (a,G) → 0 < a ∧ a ≤ d i)
    (pay : Pay C d) :
    Can C (fun i => fresh (Leftmost.install (C.a i).w (n i) (pos i) (d i) (H i) (q i)
      (pair i))) := by
  let P (i : I) := (optionalPair (pair i)).headD 0 = 1
  have ok : ∀ i, (C.on P).ok i →
      0 < ((optionalPair (pair i)).drop 1).headD 0 ∧
        ((optionalPair (pair i)).drop 1).headD 0 ≤ d i := by
    intro i hi
    have hit := hi.2
    unfold P at hit
    cases he : pair i with
    | none => simp [he,optionalPair] at hit
    | some p => exact sourceOK i hi.1 p.1 p.2 he
  refine src.save 3 (fun _ => optionalPair_length _) ?_
  intro D found old
  have good : Test D P := (found.get 0).eq (Num.lit D 1)
  have make := Can.create rank ((old size).on P) ((old cut).on P) ((old weight).on P)
    ((old e).on P) ((old dest).on P)
    ((found.get 1).on P) ((found.get 2).on P) (fun i hi => hn i hi.1)
    (fun i hi => ⟨(ok i hi).1,Nat.le_trans (ok i hi).2 (hd i hi.1)⟩)
    (Pay.down (C := D.on P) (f := d) (pay.on P) (fun i hi => (ok i hi).2))
  apply Can.congr (Can.ite good make (Can.noFresh _))
  intro i _
  simp only [P,Ctx.on,D,Ctx.replace]
  cases pair i <;> rfl

end Leftmost.RAM
