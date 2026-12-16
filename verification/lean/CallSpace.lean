import Scratch
import MatchBounds
import Longest
import LocalSearch

/-!
# Registers for individual matching calls and direct comparisons

An index uses `n.log2 + 1` bits. A matching window can be empty, in
which case its lower endpoint can exceed the length of the input.
The endpoints, matching charge and the returned summary are accounted
for separately. A direct scan carries only the index and remaining fuel.
-/

namespace Leftmost.TimedScan

open PrimitiveOps Window

universe u
variable {α : Type u} {w : Nat → α}
variable {n p h lo hi L H a b c e r l s d : Nat}

/-- Follow exactly the iterations visited by `seek`. `safe` expresses
the precondition for reading the positions tested at an iteration. -/
def SeekFits (n : Nat) (P : Nat → Prop) [DecidablePred P] (safe : Nat → Prop) :
    Nat → Nat → Nat → Prop
  | i, 0, out => Fits n 2 i ∧ out = i
  | i, f + 1, out =>
    Fits n 2 i ∧ Fits n 2 (f + 1) ∧ safe i ∧
    if P i then out = i else SeekFits n P safe (i + 1) f out

theorem seek_fits (hn : 0 < n) (P : Nat → Prop) [DecidablePred P]
    {safe : Nat → Prop} {i f : Nat} (bound : i + f ≤ n + 1)
    (range : ∀ j, i ≤ j → j < i + f → safe j) :
    SeekFits n P safe i f (seek P i f) := by
  induction f generalizing i with
  | zero => exact ⟨scaled_fits (k := 1) (by omega), rfl⟩
  | succ f ih =>
    rw [seek, SeekFits]
    refine ⟨scaled_fits (k := 1) (by omega), scaled_fits (k := 1) (by omega),
      range i (Nat.le_refl _) (by omega), ?_⟩
    split
    · rfl
    · exact ih (by omega) (fun j jl jr => range j (by omega) (by omega))

variable [DecidableEq α]

def AnchorScanFits (w : Nat → α) (n s d h : Nat) : Prop :=
  SeekFits n (fun i => w (s + i) ≠ w (s + d + i))
    (fun i => s + i < n ∧ s + d + i < n) 0 h
    (seek (fun i => w (s + i) ≠ w (s + d + i)) 0 h)

/-- The direct comparison in `reportCall` is made only after checking
that both anchor blocks fit in the window. -/
theorem anchor_scan_fits (w : Nat → α) (hn : 0 < n) (hs : s + d + h ≤ r) (hr : r ≤ n) :
    AnchorScanFits w n s d h := by
  unfold AnchorScanFits
  exact seek_fits hn _ (by omega) (by intros; omega)

def DirectFits (w : Nat → α) (n a H : Nat) : Prop :=
  SeekFits n (fun i => w i ≠ w (a + i)) (fun i => i < n ∧ a + i < n)
    0 (min H (n - a)) (direct w n a H).value

/-- The direct LCP in the singleton and exceptional branches of BlockMax. -/
theorem direct_fits (w : Nat → α) (hn : 0 < n) (a H : Nat) :
    DirectFits w n a H := by
  unfold DirectFits
  exact seek_fits hn _ (by omega) (by intros; omega)

def RightScanFits (w : Nat → α) (n r b d : Nat) : Prop :=
  SeekFits n (fun i => w (i - d) ≠ w i) (fun i => i - d < n ∧ i < n ∧ d ≤ i)
    b (r - b) (rightEnd w r b d)

theorem right_scan_fits (w : Nat → α) (hn : 0 < n) (hd : d ≤ b)
    (hb : b ≤ r) (hr : r ≤ n) : RightScanFits w n r b d := by
  unfold RightScanFits
  exact seek_fits hn _ (by omega) (by intros; omega)

def LeftScanFits (w : Nat → α) (n l a d : Nat) : Prop :=
  SeekFits n (fun i => w (a - 1 - i) ≠ w (a - 1 - i + d))
    (fun i => l ≤ a - 1 - i ∧ a - 1 - i + d < n) 0 (a - l)
    (a - leftEnd w l a d)

theorem left_scan_fits (w : Nat → α) (hn : 0 < n) (ha : a + d ≤ n) (l : Nat) :
    LeftScanFits w n l a d := by
  unfold LeftScanFits leftEnd
  have := seek_spec (fun i => w (a - 1 - i) ≠ w (a - 1 - i + d)) 0 (a - l)
  rw [Nat.sub_sub_self (by omega)]
  exact seek_fits hn _ (by omega) (by intros; omega)

/-- All registers of the exact-matching interface, excluding the
private state of the backend implementing it. -/
def QueryFits (w : Nat → α) (n p h lo hi : Nat) : Prop :=
  RequestFits n p h lo hi ∧ Fits n 1 p ∧ Fits n 1 h ∧ Fits n 5 lo ∧ Fits n 2 hi ∧
  SummaryFits n (probe w p h lo hi).value ∧ Fits n 4 (probe w p h lo hi).work

theorem query_fits (w : Nat → α) (hn : 0 < n) (ok : RequestFits n p h lo hi)
    (hl : lo ≤ 16 * n) : QueryFits w n p h lo hi := by
  have := ok.pattern
  have high := ok.high
  refine ⟨ok, index_fits (by omega), index_fits (by omega), scaled_fits (k := 4) hl,
    scaled_fits (k := 1) (by omega), summary_fits (probe_spec ..) high, ?_⟩
  have := probe_work w p h lo hi
  exact scaled_fits (k := 3) (by omega)

theorem anchor_query_fits (w : Nat → α) (hn : 0 < n) (hs : s + h ≤ r)
    (hr : r ≤ n) (hl : lo ≤ 8 * n) :
    QueryFits w n s h (s + lo) (min (s + hi) (r + 1 - h)) :=
  query_fits w hn (candidate_request hs hr) (by omega)

theorem block_query_fits (w : Nat → α) (hn : 0 < n) (ha : a ≤ n) (hl : L ≤ n) :
    QueryFits w n 0 L a (min b (n + 1 - L)) :=
  query_fits w hn (block_request hl) (by omega)

/-- In the many-hit case there are two capped periodic extensions.
A final direct comparison is possible only at the simultaneous exit. -/
def BlockFits (w : Nat → α) (n a b L : Nat) : Prop :=
  let hi := min b (n + 1 - L)
  let H := min (2 * L) n
  QueryFits w n 0 L a hi ∧
  match (probe w 0 L a hi).value with
  | .empty => True
  | .single x => DirectFits w n x H
  | .many x y z =>
    let g := y - x
    let A := rightEnd w H L g
    let E := rightEnd w (min n (z + H)) (z + L) g
    Fits n 1 g ∧ Fits n 1 A ∧ Fits n 1 E ∧
    RightScanFits w n H L g ∧ RightScanFits w n (min n (z + H)) (z + L) g ∧
    (A < H ∧ contains (.many x y z) (E - A) = true → DirectFits w n (E - A) H)

theorem block_fits (w : Nat → α) (hn : 0 < n) (ha : a ≤ n) (hl : L ≤ n)
    (hw : b ≤ a + L) : BlockFits w n a b L := by
  refine ⟨block_query_fits w hn ha hl, ?_⟩
  have valid := probe_spec w 0 L a (min b (n + 1 - L))
  split
  · trivial
  · exact direct_fits w hn _ _
  · rename_i x y z eq
    rw [eq] at valid
    have h := (short_window valid (by omega)).2.1
    have hz := valid.last.2.1
    let H := min (2 * L) n
    have left : L ≤ H := by omega
    have right : z + L ≤ min n (z + H) := by omega
    have hd : y - x ≤ L := by omega
    have hd' : y - x ≤ z + L := by omega
    have al := (rightEnd_spec w hd left).2.1
    have er := (rightEnd_spec w hd' right).2.1
    exact ⟨index_fits (by omega), index_fits (Nat.le_trans al (by omega)),
      index_fits (Nat.le_trans er (by omega)),
      right_scan_fits w hn hd left (by omega), right_scan_fits w hn hd' right (by omega),
      fun _ => direct_fits w hn _ _⟩

/-- The forward `first` and reverse `largest` iterations on the two
summaries only test distances in `[L,H]`. Both reflected and translated
membership indices fit in one word. Empty ranges use zero fuel. -/
def PieceScansFit (w : Nat → α) (n e b L H : Nat) : Prop :=
  let f := (twoStream w e b L H).value
  let m := H + 1 - L
  let safe := fun d => L ≤ d ∧ d ≤ H ∧ Fits n 1 (e - d) ∧ Fits n 1 (b + (d - L))
  SeekFits n (fun i => f i = true) safe L m (seek (fun i => f i = true) L m) ∧
  SeekFits n (fun i => f (H - i) = true) (fun i => safe (H - i)) 0 m
    (seek (fun i => f (H - i) = true) 0 m)

/-- Both summaries, the combined charge and both possible scans of a
two-stream comparison. Empty ranges require no matching state. -/
def PiecesFit (w : Nat → α) (n e b L H : Nat) : Prop :=
  Fits n 5 (twoStream w e b L H).work ∧
  (L ≤ H →
    QueryFits w n b L (e - H) (e - L + 1) ∧
    QueryFits w n (e - L) L b (b + (H - L) + 1)) ∧
  PieceScansFit w n e b L H

theorem pieces_fit (w : Nat → α) (hn : 0 < n) (hl : L ≤ n) (he : H ≤ e)
    (hen : e ≤ n) (hb : b + H ≤ n) (h2 : H < 2 * L) :
    PiecesFit w n e b L H := by
  have cost := twoStream_work w e b h2
  refine ⟨scaled_fits (k := 4) (by omega), ?_, ?_⟩
  · intro valid
    obtain ⟨first, last⟩ := stream_requests valid he hen hb
    exact ⟨query_fits _ hn first (by omega), query_fits _ hn last (by omega)⟩
  · unfold PieceScansFit
    dsimp only
    constructor <;> apply seek_fits hn _ (by omega) <;> intro j lo hi <;>
      exact ⟨by omega, by omega, index_fits (by omega), index_fits (by omega)⟩

/-- All calls in `localStep`, with the actual guards from its internal
and one-sided distance cases. The both-external case needs no matcher. -/
def LocalRequests (w : Nat → α) (n c L H : Nat) : Prop :=
  PiecesFit w n c c L (min H (min c (n - c))) ∧
  (max L (c + 1) ≤ min H (n - c) →
    QueryFits w n 0 c (max L (c + 1)) (min H (n - c) + 1)) ∧
  (max L (n - c + 1) ≤ min H c →
    QueryFits w n c (n - c) (c - min H c) (c - max L (n - c + 1) + 1))

theorem local_requests (w : Nat → α) (hn : 0 < n) (hc : c ≤ n)
    (hl : L ≤ n) (h2 : H < 2 * L) :
    LocalRequests w n c L H :=
  ⟨pieces_fit w hn hl (by omega) hc (by omega) (by omega),
    fun _ => query_fits _ hn (left_request hc) (by omega),
    fun _ => query_fits _ hn (right_request hc) (by omega)⟩

end Leftmost.TimedScan
