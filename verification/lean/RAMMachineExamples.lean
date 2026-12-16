import RAMMachineBounds

/-!
# Executable boundary checks for the word machine

The observer drives the same `Config.step` used by the proof. It refuses
to accept an invalid control transfer, an unfinished computation or a
state exceeding either static bound. Step and peak counters live only
in the test harness.
-/

namespace Leftmost.RAM.Machine.Examples

private def observe (C : Config) : Nat → State → Nat → Nat → Option (List Nat × Nat × Nat)
  | 0, _, _, _ => none
  | fuel+1, s, ticks, peak =>
    if s.live > slots C.k C.root || s.stack.length > depth C.root then none
    else
      let peak := max peak s.live
      match C.step s with
      | some u => observe C fuel u (ticks+1) peak
      | none =>
        match s with
        | ⟨.ret, y, [], [], []⟩ => some (y, ticks, peak)
        | _ => none

private def sample (p : Code) (x : List Nat) (n k : Nat)
    (same : Nat → Nat → Bool := fun i j => i == j) :=
  observe ⟨same, n, k, p⟩ 50000 (start p x) 0 0

private def positive : Code := .seq (.fan (.prim (.lit 0)) (.prim .id)) (.prim (.bin .lt))
private def dec : Code := .seq (.fan (.prim .id) (.prim (.lit 1))) (.prim (.bin .sub))

/-- Both loops count down. Each outer iteration must recover its own
decremented argument after the inner loop returns a different value. -/
private def nested : Code :=
  let inner := Code.loop (.cond positive
    (.fan (.prim (.lit 1)) dec) (.fan (.prim (.lit 0)) (.prim (.lit 17))))
  let again := Code.seq (.fan dec inner) (.prim (.take 1))
  .loop (.cond positive (.fan (.prim (.lit 1)) again)
    (.fan (.prim (.lit 0)) (.fan (.prim (.lit 7)) (.prim (.lit 9)))))

private def result (p : Code) (xs : List Nat) :=
  (sample p xs 3 4).map Prod.fst

-- More iterations change the exact instruction count but keep the same peak.
#guard sample nested [4] 4 4 == some ([7, 9], 1402, 68)
#guard sample nested [8] 8 4 == some ([7, 9], 3918, 68)
#guard sample (.loop (.prim .id)) [2] 3 4 == none

-- The loaded word has eight bits. All operands fit before the operation.
#guard result (.prim (.bin .mul)) [250, 250] == some [36]
#guard result (.prim (.bin .shl)) [1, 8] == some [0]
#guard result (.prim (.bin .add)) [255, 1] == some [0]
#guard result (.prim (.bin .sub)) [0, 1] == some [0]

-- A bad index maps to zero. The empty input makes no call to the oracle.
#guard result (.prim (.bin .sym)) [5, 0] == some [1]
#guard result (.prim (.bin .sym)) [5, 2] == some [0]
#guard (sample (.prim (.bin .sym)) [5, 2] 0 4 (fun _ _ => false)).map Prod.fst == some [1]

-- Oversized slice counts terminate at the end of the stack.
#guard result (.fan (.prim (.take 9999999)) (.prim (.drop 9999999))) [5, 6] == some [5, 6]
#guard result (.fan (.prim .nil) (.prim .id)) [8, 7, 6] == some [8, 7, 6]
#guard result (.fan (.prim (.drop 1)) (.prim (.take 1))) [1, 2, 3] == some [2, 3, 1]

end Leftmost.RAM.Machine.Examples
