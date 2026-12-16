import GSScan

/-!
# Read intervals and register bounds for the matcher

`Reach` follows the four loops in `GSSearch`, `GSParse` and `GSScan`,
including subcalls, with `pushHit` as the consumer. It is a proposition,
not an extra runtime log. A frame holds the arguments local to one loop.
The shared arguments `p,h,lo,hi` and the read-only word do not change.

Self calls are tail calls. Non-tail nesting is at most three loop frames,
from preprocessing to a root search to a prefix comparison, or two frames
from the text scan to a prefix comparison. We bound all local fields,
including fuel and work counters, as well as both positions of every read.
-/

namespace Leftmost.GS

open Window PrimitiveOps

universe u
variable {α : Type u} {w : Nat → α} {a b x n m i d e r q : Nat}

variable {p h lo hi z m' k cost fuel : Nat} {s : Scope} {v : Split}

/-- Local arguments of each loop. The order agrees with the corresponding
tail-recursive definition after removing the fixed request parameters. -/
inductive Frame where
  | prep (u k cost fuel : Nat)
  | root (a n : Nat) (s : Scope) (d m cost fuel : Nat)
  | cmp (a b i cost fuel : Nat)
  | scan (v : Split) (cur : Cursor) (acc : Summary) (cost fuel : Nat)

def rootStart (a n : Nat) (s : Scope) : Frame :=
  .root a n s (s.extent-s.root+1) 0 0 (n+1)

def cmpStart (a b n m : Nat) : Frame := .cmp a b m 0 (n-m)

/-- Entry points, nesting, and recursive branches of the timed program.
The only symbol reads are at `.cmp` frames with positive fuel. -/
inductive Reach (w : Nat → α) [DecidableEq α] (p h lo hi : Nat) : Frame → Prop
  | prepare : Reach w p h lo hi (.prep 0 0 0 (h+1))
  | search : Reach w p h lo hi
      (.scan (parse w p h).value ⟨lo,0⟩ .empty (parse w p h).work (hi-lo))
  | first {u k cost f : Nat} :
      Reach w p h lo hi (.prep u k cost (f+1)) →
      Reach w p h lo hi (rootStart (p+u) (h-u) ⟨0,0⟩)
  | extend {u k cost f r : Nat} :
      Reach w p h lo hi (.prep u k cost (f+1)) →
      (roots w (p+u) (h-u) ⟨0,0⟩).value = r → r ≠ 0 →
      Reach w p h lo hi (cmpStart (p+u) (p+u+r) (h-u-r) (3*r))
  | short {u k cost f : Nat} {b : Timed Scope} :
      Reach w p h lo hi (.prep u k cost (f+1)) →
      front w (p+u) (h-u) = b → b.value.root ≠ 0 → b.value.root < k →
      Reach w p h lo hi (.prep (u+strip b.value) k (cost+b.work+1) f)
  | second {u k cost f : Nat} {b : Timed Scope} :
      Reach w p h lo hi (.prep u k cost (f+1)) →
      front w (p+u) (h-u) = b → b.value.root ≠ 0 → k ≤ b.value.root →
      Reach w p h lo hi (rootStart (p+u) (h-u) b.value)
  | longer {u k cost f : Nat} {b : Timed Scope} {z : Timed Nat} :
      Reach w p h lo hi (.prep u k cost (f+1)) →
      front w (p+u) (h-u) = b → b.value.root ≠ 0 → k ≤ b.value.root →
      roots w (p+u) (h-u) b.value = z → z.value ≠ 0 →
      Reach w p h lo hi (.prep (u+strip b.value) z.value (cost+b.work+1+z.work) f)
  | test {a n d m cost f : Nat} {s : Scope} :
      Reach w p h lo hi (.root a n s d m cost (f+1)) → 4*d ≤ n →
      Reach w p h lo hi (cmpStart a (a+d) (3*d) m)
  | miss {a n d m cost f : Nat} {s : Scope} {l : Timed Nat} :
      Reach w p h lo hi (.root a n s d m cost (f+1)) → 4*d ≤ n →
      common w a (a+d) (3*d) m = l → l.value ≠ 3*d →
      Reach w p h lo hi (.root a n s (d+(move s l.value).step) (move s l.value).keep
        (cost+l.work+1) f)
  | compare {a b i cost f : Nat} :
      Reach w p h lo hi (.cmp a b i cost (f+1)) → w (a+i) = w (b+i) →
      Reach w p h lo hi (.cmp a b (i+1) (cost+1) f)
  | suffix {v : Split} {c : Cursor} {acc : Summary} {cost f : Nat} :
      Reach w p h lo hi (.scan v c acc cost (f+1)) → c.start < hi →
      Reach w p h lo hi (cmpStart (p+v.cut) (c.start+v.cut) (h-v.cut) c.kept)
  | prefixCheck {v : Split} {c : Cursor} {acc : Summary} {cost f : Nat} :
      Reach w p h lo hi (.scan v c acc cost (f+1)) → c.start < hi →
      (common w (p+v.cut) (c.start+v.cut) (h-v.cut) c.kept).value = h-v.cut →
      Reach w p h lo hi (cmpStart p c.start v.cut 0)
  | advance {v : Split} {c : Cursor} {acc : Summary} {cost f : Nat} {out : Timed Output} :
      Reach w p h lo hi (.scan v c acc cost (f+1)) → c.start < hi →
      GS.advance w p h v c = out →
      Reach w p h lo hi (.scan v out.value.next
        (if out.value.hit then pushHit acc c.start else acc) (cost+out.work) f)

private def Within (lo hi : Nat) : Summary → Prop
  | .empty => True
  | .single x => lo ≤ x ∧ x < hi
  | .many x y z => lo ≤ x ∧ x < hi ∧ lo ≤ y ∧ y < hi ∧ lo ≤ z ∧ z < hi

private theorem Within.push {acc : Summary} (ok : Within lo hi acc) (l : lo ≤ x)
    (r : x < hi) : Within lo hi (pushHit acc x) := by
  cases acc <;> simp only [Within, pushHit] at * <;> omega

private def Invariant (w : Nat → α) (p h lo hi : Nat) : Frame → Prop
  | .prep u k cost f =>
    Ready w p h u k ∧ cost ≤ 21*u+17*k ∧ f ≤ h+1
  | .root a n s d m cost f =>
    p ≤ a ∧ a+n = p+h ∧ s.root ≤ s.extent ∧ s.extent ≤ n ∧
    d ≤ n+1 ∧ m ≤ 3*d ∧ Same w a (a+d) m ∧ cost ≤ 6*d+m ∧ f ≤ n+1 ∧
    (0 < s.root → Band w a s.extent s.root)
  | .cmp a b i cost f =>
    cost ≤ i ∧ i+f ≤ h ∧ p ≤ a ∧ a+i+f ≤ p+h ∧
    ((p ≤ b ∧ b+i+f ≤ p+h) ∨ (lo ≤ b ∧ b+i+f+1 ≤ hi+h))
  | .scan v cur acc cost f =>
    Prepared w p h v ∧ Aligned w p h v cur ∧ Within lo hi acc ∧ lo ≤ cur.start ∧
    (cur.start = lo ∨ cur.start+cur.kept ≤ hi+h) ∧ f ≤ hi-lo ∧
    cost ≤ 24*(h+1)+11*(cur.start-lo)+cur.kept

private theorem initRoot (l : p ≤ a) (r : a+n = p+h)
    (root : s.root ≤ s.extent) (extent : s.extent ≤ n)
    (period : 0 < s.root → Band w a s.extent s.root) :
    Invariant w p h lo hi (rootStart a n s) :=
  ⟨l, r, root, extent, by omega, Nat.zero_le _,
    fun i hi => False.elim (Nat.not_lt_zero i hi), Nat.zero_le _, Nat.le_refl _, period⟩

private theorem initCmp (size : m ≤ n) (l : p ≤ a) (r : a+n ≤ p+h)
    (other : (p ≤ b ∧ b+n ≤ p+h) ∨ (lo ≤ b ∧ b+n+1 ≤ hi+h)) :
    Invariant w p h lo hi (cmpStart a b n m) := by
  simp only [Invariant, cmpStart]
  omega

private theorem bounds_move (s : Scope) (q : Nat) :
    0 < (move s q).step ∧ (move s q).step + (move s q).keep ≤ q+1 ∧
    q+1 ≤ 5*(move s q).step + (move s q).keep := by
  unfold move
  split <;> simp only [InScope] at * <;> omega

private theorem retained (copy : Same w a b q)
    (per : 0 < s.root → Band w a s.extent s.root) :
    Same w a (b+(move s q).step) (move s q).keep := by
  unfold move
  split
  · rename_i inside
    obtain ⟨pos, lo, hi⟩ := inside
    intro i lt
    change i < q-s.root at lt
    have eq := (per pos).copy (Nat.le_refl a) (m := q-s.root) (by omega) i lt
    rw [Nat.add_assoc] at eq
    change w (a+i) = w (b+s.root+i)
    rw [Nat.add_assoc]
    exact eq.trans (copy _ (by omega))
  · exact fun i hi => False.elim (Nat.not_lt_zero i hi)

variable [DecidableEq α] {frame : Frame}

private theorem front_present {b : Timed Scope} (eq : front w a n = b)
    (pos : b.value.root ≠ 0) : First w a n b.value ∧ b.work ≤ 4*b.value.extent := by
  have found := front_spec w a n
  rw [eq] at found
  rcases found with ⟨blank, _⟩ | present
  · exact False.elim (pos (congrArg Scope.root blank))
  · exact present

private theorem Reach.invariant (run : Reach w p h lo hi frame) :
    Invariant w p h lo hi frame := by
  induction run with
  | prepare => exact ⟨.inl ⟨rfl, rfl⟩, Nat.zero_le _, Nat.le_refl _⟩
  | search =>
    obtain ⟨ok, charge⟩ := parse_spec w p h
    refine ⟨ok, ⟨Nat.zero_le _, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩,
      trivial, Nat.le_refl _, ?_, Nat.le_refl _, ?_⟩
    · exact .inl rfl
    · exact show (parse w p h).work ≤ 24*(h+1)+11*(lo-lo)+0 by omega
  | first _ ih =>
    have := ih.1.size
    exact initRoot (by omega) (by omega) (Nat.le_refl 0) (Nat.zero_le _)
      (fun h => False.elim (Nat.lt_irrefl 0 h))
  | @extend u k cost f r _ eq nz ih =>
    have := ih.1.size
    have result := roots_spec (show Active w (p+u) (h-u) ⟨0,0⟩ from .inl rfl)
    rcases result with ⟨zero, _⟩ | ⟨found, _⟩
    · omega
    have := found.power.fits
    exact initCmp (by omega) (by omega) (by omega) (.inl ⟨by omega, by omega⟩)
  | short _ eq nz small ih =>
    obtain ⟨ok, spent, enough⟩ := ih
    obtain ⟨first, fee⟩ := front_present eq nz
    obtain ⟨l, _, u⟩ := first.strip_size
    exact ⟨ok.short first small, by omega, by omega⟩
  | second _ eq nz _ ih =>
    have := ih.1.size
    have first := (front_present eq nz).1
    have := first.lower
    exact initRoot (by omega) (by omega) (by omega) first.upper (fun _ => first.band)
  | longer _ eq nz large second hit ih =>
    obtain ⟨ok, spent, enough⟩ := ih
    obtain ⟨first, fee⟩ := front_present eq nz
    obtain ⟨l, _, u⟩ := first.strip_size
    have result := roots_spec (Or.inr first)
    rw [second] at result
    rcases result with ⟨zero, _⟩ | ⟨found, charge⟩
    · contradiction
    obtain ⟨growth, ready⟩ := ok.next first large found
    exact ⟨ready, by omega, by omega⟩
  | test _ fit ih =>
    obtain ⟨lo, hi, _, _, _, kept, _⟩ := ih
    exact initCmp kept lo (by omega) (.inl ⟨by omega, by omega⟩)
  | @miss a n d m cost f s l _ bound eq miss ih =>
    obtain ⟨lo, hi, root, extent, _, kept, copy, spent, enough, periodic⟩ := ih
    have c := common_spec copy kept
    rw [eq] at c
    have := c.upper
    have := c.ticks
    have := bounds_move s l.value
    refine ⟨lo, hi, root, extent, by omega, by omega, ?_, by omega, by omega, periodic⟩
    rw [← Nat.add_assoc]
    exact retained c.copy periodic
  | compare _ _ ih => simp only [Invariant] at *; omega
  | suffix _ inside ih =>
    obtain ⟨ok, state, _, _, _⟩ := ih
    have := ok.fits
    exact initCmp state.len (by omega) (by omega) (.inr ⟨by omega, by omega⟩)
  | prefixCheck _ inside _ ih =>
    obtain ⟨ok, _, _, _, _⟩ := ih
    have := ok.fits
    exact initCmp (Nat.zero_le _) (by omega) (by omega) (.inr ⟨by omega, by omega⟩)
  | advance _ inside eq ih =>
    obtain ⟨ok, state, acc, lower, upper, f, spent⟩ := ih
    have progress := advance_spec ok state
    rw [eq] at progress
    have := progress.forward
    have := progress.range
    have := progress.ticks
    refine ⟨ok, progress.valid, ?_, by omega, by omega, by omega, by omega⟩
    split
    · exact acc.push lower inside
    · exact acc

/-- Both arguments of each executed equality comparison are in the
requested input. In the text the latest possible right endpoint is the
exclusive bound `hi+h-1`. Empty windows require no lower-bound premise. -/
theorem Reach.addresses (run : Reach w p h lo hi (.cmp a b i cost (fuel+1))) :
    (p ≤ a+i ∧ a+i < p+h) ∧
    ((p ≤ b+i ∧ b+i < p+h) ∨ (lo ≤ b+i ∧ b+i+1 < hi+h)) := by
  have := run.invariant
  simp only [Invariant] at this
  omega

theorem Reach.reads (run : Reach w p h lo hi (.cmp a b i cost (fuel+1)))
    (pat : p+h ≤ n) (txt : hi+h ≤ n+1) : a+i < n ∧ b+i < n := by
  have := run.addresses
  omega

/-- The numeric fields of a loop frame, listed for counting only. The
constructor tags are from fixed finite sets. -/
def Frame.registers : Frame → List Nat
  | .prep u k cost f => [u, k, cost, f]
  | .root a n s d m cost f => [a, n, s.root, s.extent, d, m, cost, f]
  | .cmp a b i cost f => [a, b, i, cost, f]
  | .scan v cur acc cost f =>
    [v.cut, v.scope.root, v.scope.extent, cur.start, cur.kept, cost, f] ++
      match acc with
      | .empty => []
      | .single x => [x]
      | .many x y z => [x,y,z]

/-- Bounded frame size throughout preparation and matching, including
the summary. Separating `lo` covers queries with an empty window whose
lower endpoint can be far beyond the input. -/
theorem Reach.storage (run : Reach w p h lo hi frame) :
    frame.registers.length ≤ 10 ∧ ∀ j ∈ frame.registers, j ≤ max lo (36*(p+h+hi+1)) := by
  have inv := run.invariant
  cases frame with
  | prep =>
    have := inv.1.size
    simp only [Invariant] at inv
    simp [Frame.registers]
    omega
  | root =>
    simp only [Invariant] at inv
    simp [Frame.registers]
    omega
  | cmp =>
    simp only [Invariant] at inv
    simp [Frame.registers]
    omega
  | scan v cur acc cost f =>
    obtain ⟨ok, state, summary, _, _, _, _⟩ := inv
    have := ok.fits
    have := state.len
    have scope : v.scope.root ≤ h ∧ v.scope.extent ≤ h := by
      rcases ok.active with empty | present
      · rw [empty]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · have := present.upper
        have := present.lower
        omega
    cases acc <;> simp [Frame.registers, Within] at summary ⊢ <;> omega

end Leftmost.GS
