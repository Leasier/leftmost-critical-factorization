import Matching
import Equality

/-!
# Matching windows stay inside the input

`Nat → α` makes indexing total. The bounds here show that a matching
backend needs only the given prefix of length `n`. In particular, the
summary is independent of any padding used beyond the input.
-/

namespace Leftmost.PrimitiveOps

open Window

universe u v
variable {α : Type u} {β : Type v} {w : Nat → α} {z : Nat → β}
variable {n p h lo hi s r a b e c L H : Nat}

/-- Bounds for pattern and text with a half-open interval of starts.
An empty interval (including `hi < lo`) needs no text. -/
structure RequestFits (n p h _lo hi : Nat) : Prop where
  pattern : p + h ≤ n
  text : hi + h ≤ n + 1

theorem RequestFits.high (ok : RequestFits n p h lo hi) : hi ≤ n + 1 :=
  Nat.le_trans (Nat.le_add_right hi h) ok.text

theorem RequestFits.indices (ok : RequestFits n p h lo hi) {x i : Nat}
    (hx : x < hi) (hi' : i < h) : p + i < n ∧ x + i < n := by
  obtain ⟨_, _⟩ := ok
  omega

theorem RequestFits.hit_iff (ok : RequestFits n p h lo hi)
    (eq : SamePattern w z n) (x : Nat) :
    Hit w p h lo hi x ↔ Hit z p h lo hi x := by
  unfold Hit Same
  refine and_congr_right fun _ => and_congr_right fun hx =>
    forall_congr' fun i => forall_congr' fun hi' => ?_
  exact eq _ _ (ok.indices hx hi').1 (ok.indices hx hi').2

/-- Even across alphabets and different exact backends, the first,
second and last starts and the allowance in `Matcher.call` agree. -/
theorem RequestFits.call_eq (ok : RequestFits n p h lo hi)
    (eq : SamePattern w z n) (m : Matcher w) (k : Matcher z) :
    m.call p h lo hi = k.call p h lo hi := by
  have same (x : Nat) := ok.hit_iff eq x
  suffices valid : Valid z p h lo hi (m.run p h lo hi) by
    unfold Matcher.call
    rw [valid.unique (k.valid p h lo hi)]
  have hm := m.valid p h lo hi
  generalize m.run p h lo hi = summary at hm ⊢
  cases summary with
  | empty => exact fun i hit => hm i ((same i).mpr hit)
  | single x => exact ⟨(same x).mp hm.1, fun i hit => hm.2 i ((same i).mpr hit)⟩
  | many x y t =>
    exact ⟨(same x).mp hm.first, (same y).mp hm.second, (same t).mp hm.last,
      hm.lt, fun i hit => hm.least i ((same i).mpr hit),
      fun i hit => hm.next i ((same i).mpr hit),
      fun i hit => hm.greatest i ((same i).mpr hit)⟩

/-- Anchor query in `candidateList`. -/
theorem candidate_request (hs : s + h ≤ r) (hr : r ≤ n) :
    RequestFits n s h (s + lo) (min (s + hi) (r + 1 - h)) :=
  ⟨by omega, by omega⟩

/-- Prefix query in `blockMax`. -/
theorem block_request (hL : L ≤ n) :
    RequestFits n 0 L a (min b (n + 1 - L)) :=
  ⟨by omega, by omega⟩

/-- The two calls for the first and last length-`L` pieces. -/
def StreamsFit (n e b L H : Nat) : Prop :=
  RequestFits n b L (e - H) (e - L + 1) ∧
  RequestFits n (e - L) L b (b + (H - L) + 1)

theorem stream_requests (hl : L ≤ H) (he : H ≤ e) (hen : e ≤ n) (hb : b + H ≤ n) :
    StreamsFit n e b L H :=
  ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem border_requests (hl : L ≤ min (2 * L - 1) (n - 1)) :
    StreamsFit n n 0 L (min (2 * L - 1) (n - 1)) :=
  stream_requests hl (by omega) (by omega) (by omega)

theorem internal_requests (hc : c ≤ n) (hl : L ≤ min H (min c (n - c))) :
    StreamsFit n c c L (min H (min c (n - c))) :=
  stream_requests hl (by omega) hc (by omega)

theorem left_request (hc : c ≤ n) :
    RequestFits n 0 c (max L (c + 1)) (min H (n - c) + 1) :=
  ⟨by omega, by omega⟩

theorem right_request (hc : c ≤ n) :
    RequestFits n c (n - c) (c - min H c) (c - max L (n - c + 1) + 1) :=
  ⟨by omega, by omega⟩

end Leftmost.PrimitiveOps
