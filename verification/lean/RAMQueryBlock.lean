import RAMQueryScan
import RAMQuerySummary

/-!
# Capped block maxima on the word machine

The matcher is called once per block. A singleton needs one capped
direct comparison. With several reports, two extensions determine the
common value and the one possible location for an additional comparison.
-/

namespace Leftmost.RAM.Query

open PrimitiveOps Window

variable {I : Type} {C : Ctx I}
variable {n a b L H x y z A E : I → Nat} {s : I → Summary}

private def finish_num (size : Num C n) (cap : Num C H) (start : Num C x)
    (left : Num C A) (right : Num C E) (data : Can C (fun i => summary (s i)))
    (eq : ∀ i, C.ok i → n i = (C.a i).n)
    (pay : Pay C (fun i => (finish (C.a i).w (n i) (H i) (x i) (A i) (E i) (s i)).work)) :
    Num C (fun i => (finish (C.a i).w (n i) (H i) (x i) (A i) (E i) (s i)).value) := by
  let tryExtra := fun i => A i < H i ∧ contains (s i) (E i - A i) = true
  have base := left.min (right.sub start)
  have pos := right.sub left
  apply Num.branch ((left.lt cap).and (membership data pos))
  · have compare := direct_num (size.on tryExtra) (pos.on tryExtra) (cap.on tryExtra)
      (fun i hi => eq i hi.1)
      ((pay.on tryExtra).down (by
        intro i hi
        have h := hi.2
        unfold tryExtra at h
        simp only [finish, direct, h, true_and, ↓reduceIte]
        omega))
    refine Num.congr ((base.on tryExtra).max compare) ?_
    intro i hi
    have h := hi.2
    unfold tryExtra at h
    simp only [finish, Ctx.on, h, true_and, ↓reduceIte]
  · refine Num.congr (base.on _) ?_
    intro i hi
    simp only [finish, hi.2, ↓reduceIte]

private def many_num (size : Num C n) (low : Num C L) (cap : Num C H)
    (first : Num C x) (second : Num C y) (last : Num C z)
    (ok : ∀ i, C.ok i → n i = (C.a i).n ∧ L i ≤ H i ∧ H i ≤ n i ∧
      y i - x i ≤ L i ∧ z i + L i ≤ n i)
    (pay : Pay C (fun i => (process (C.a i).w (n i) (L i) (H i) (.many (x i) (y i) (z i))).work)) :
    Num C (fun i => (process (C.a i).w (n i) (L i) (H i) (.many (x i) (y i) (z i))).value) := by
  have gap := second.sub first
  have a : Num C (fun i => rightEnd (C.a i).w (H i) (L i) (y i - x i)) :=
    Impl.call rightEnd_impl (C := C) (fun i => (H i, L i, y i - x i))
      (cap.cons (low.cons gap))
      (by
        intro i hi
        obtain ⟨eq, hl, hh, hg, _⟩ := ok i hi
        exact ⟨hg, hl, Nat.le_trans hh (Nat.le_of_eq eq)⟩)
      (pay.down (by
        intro i _
        simp only [process]
        omega))
  have e : Num C (fun i =>
      rightEnd (C.a i).w (min (n i) (z i + H i)) (z i + L i) (y i - x i)) :=
    Impl.call rightEnd_impl (C := C)
      (fun i => (min (n i) (z i + H i), z i + L i, y i - x i))
      ((size.min (last.add cap)).cons ((last.add low).cons gap))
      (by
        intro i hi
        obtain ⟨eq, hl, _, hg, hz⟩ := ok i hi
        dsimp only
        exact ⟨by omega, by omega, by omega⟩)
      (pay.down (by
        intro i _
        simp only [process]
        omega))
  refine Can.save (a.cons e) 2 (fun _ => rfl) ?_
  intro D saved old
  have data : Can C (fun i => summary (.many (x i) (y i) (z i))) :=
    (Num.lit C 2).cons (first.cons (second.cons last))
  have left : Num D (fun i => rightEnd (C.a i).w (H i) (L i) (y i - x i)) := saved.get 0
  have right : Num D (fun i =>
      rightEnd (C.a i).w (min (n i) (z i + H i)) (z i + L i) (y i - x i)) := saved.get 1
  exact finish_num (old size) (old cap) (old first) left right (old data)
    (fun i hi => (ok i hi).1)
    (pay.down (by
      intro i _
      simp only [process, D, Ctx.replace]
      omega))

private def field (s : Summary) (j : Nat) := ((summary s).drop j).headD 0

private theorem empty_case {s : Summary} (h : field s 0 = 0) : s = .empty := by
  cases s <;> simp [field, summary] at *

private theorem one_case {s : Summary} (h : field s 0 = 1) : s = .single (field s 1) := by
  cases s <;> simp [field, summary] at *

private theorem many_case {s : Summary} (h : field s 0 ≠ 0) (j : field s 0 ≠ 1) :
    s = .many (field s 1) (field s 2) (field s 3) := by
  cases s <;> simp [field, summary] at *

private def process_num (size : Num C n) (low : Num C L) (cap : Num C H)
    (data : Can C (fun i => summary (s i)))
    (ok : ∀ i, C.ok i → n i = (C.a i).n ∧ L i ≤ H i ∧ H i ≤ n i ∧
      ∀ x y z, s i = .many x y z → y - x ≤ L i ∧ z + L i ≤ n i)
    (pay : Pay C (fun i => (process (C.a i).w (n i) (L i) (H i) (s i)).work)) :
    Num C (fun i => (process (C.a i).w (n i) (L i) (H i) (s i)).value) := by
  have get (j : Nat) : Num C (fun i => field (s i) j) := data.get j
  let nonempty := fun i => ¬ field (s i) 0 = 0
  let one := fun i => field (s i) 0 = 1
  apply Num.branch ((get 0).eq (Num.lit C 0))
  · refine Num.congr (Num.lit _ 0) ?_
    intro i hi
    rw [empty_case hi.2]
    rfl
  apply Num.branch (((get 0).eq (Num.lit C 1)).on nonempty)
  · have compare := direct_num ((size.on nonempty).on one) (((get 1).on nonempty).on one)
      ((cap.on nonempty).on one) (fun i hi => (ok i hi.1.1).1)
      (((pay.on nonempty).on one).down (by
        intro i hi
        conv => rhs; rw [one_case hi.2]
        simp only [process, direct]
        omega))
    apply Num.congr compare
    intro i hi
    conv => rhs; rw [one_case hi.2]
    rfl
  · let several := fun i => ¬ one i
    have getMany (j : Nat) := ((get j).on nonempty).on several
    have ans := many_num ((size.on nonempty).on several) ((low.on nonempty).on several)
      ((cap.on nonempty).on several) (getMany 1) (getMany 2) (getMany 3)
      (by
        intro i hi
        obtain ⟨eq, hl, hh, lots⟩ := ok i hi.1.1
        exact ⟨eq, hl, hh, lots _ _ _ (many_case hi.1.2 hi.2)⟩)
      (((pay.on nonempty).on several).down (by
        intro i hi
        conv => rhs; rw [many_case hi.1.2 hi.2]
        exact Nat.le_refl _))
    apply Num.congr ans
    intro i hi
    conv => rhs; rw [many_case hi.1.2 hi.2]
    rfl

def block_num (gs : ProbeImpl) (size : Num C n) (start : Num C a)
    (stop : Num C b) (low : Num C L)
    (ok : ∀ i, C.ok i → n i = (C.a i).n ∧ a i ≤ n i ∧ L i ≤ n i ∧ b i ≤ a i + L i)
    (pay : Pay C (fun i => (blockMax (C.a i).w (n i) (a i) (b i) (L i)).work)) :
    Num C (fun i => (blockMax (C.a i).w (n i) (a i) (b i) (L i)).value) := by
  have hi := stop.min ((size.add (Num.lit C 1)).sub low)
  have data := match_words gs (Num.lit C 0) low start hi
    (by
      intro i hx
      obtain ⟨eq, ha, hl, _⟩ := ok i hx
      rw [eq]
      exact TimedScan.block_query_fits _ (C.a i).pos (by omega) (by omega))
    (pay.down (fun i _ => by simp only [blockMax]; omega))
  have cap := ((Num.lit C 2).mul low).min size
  refine Can.save data 4 (fun _ => summary_length _) ?_
  intro D saved old
  refine process_num (old size) (old low) (old cap) saved ?_
    (pay.down (fun _ _ => by simp only [blockMax, D, Ctx.replace]; omega))
  intro i hx
  obtain ⟨eq, ha, hl, width⟩ := ok i hx
  refine ⟨eq, by omega, by omega, ?_⟩
  intro x y z many
  have valid := probe_spec (C.a i).w 0 (L i) (a i) (min (b i) (n i + 1 - L i))
  rw [many] at valid
  have small := (short_window valid (by omega)).2.1
  have right := valid.last.2.1
  exact ⟨by omega, by omega⟩

end Leftmost.RAM.Query
