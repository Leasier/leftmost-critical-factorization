import Main

/-!
# Optional executable regressions

Run `python3 check.py --stress`. These tests exercise the evaluator on
small words and a genuine partial jump at the paper's quantization setting.
The general proofs do not use the results of this program.
-/

open Leftmost Leftmost.PrimitiveOps Leftmost.TimedScan

private def exhaustive (radix limit : Nat) : IO Unit := do
  let mut count := 0
  for n in [1:limit+1] do
    for code in [:radix^n] do
      let w := fun i => code / radix^i % radix
      let p := globalPeriod w n
      let expected := seek (fun i => mu w n i = p) 0 (n+1)
      let result := solve w n
      unless result.value == expected && result.work ≤ 7893000*n do
        throw (IO.userError s!"failure at radix {radix}, length {n}, code {code}")
      count := count + 1
  IO.println s!"Checked {count} words over {radix} symbols through length {limit}."

/-- `111 (A A 1) (A A 1) 11` with `A = 0^(a-1) 1`. -/
private def family (a i : Nat) : Bool :=
  if i < 3 ∨ 3+2*(2*a+1) ≤ i then true
  else
    let pos := (i-3) % (2*a+1)
    pos == 2*a || pos % a == a-1

private def partialJump : IO Unit := do
  let a := 2048
  let w := family a
  let n := 4*a + 7
  let p := (period w n).value
  let mut s := (startCall w n p).value
  -- The next five steps install a target and carry it across a unit step.
  for expected in [2050, 2052, 4098, 4101, 6147] do
    let d := (localPeriod w n p s.cut).value
    s := (stepCall w n p s.cut s.table d).value
    unless s.cut == expected do throw (IO.userError "unexpected scan prefix")
  let d := (localPeriod w n p s.cut).value
  let h := (extensionCall w n s.cut d).value
  let saved := (readSlot s.table (bucket d)).saved
  let jump := (jumpCall w n d h s.cut saved).value
  unless p == 8196 && d == a && h == 6148 && quantum d == 2 && jump == 2046 do
    throw (IO.userError "missing partial target hit")
  s := (stepCall w n p s.cut s.table d).value
  let last := (localPeriod w n p s.cut).value
  let final := (stepCall w n p s.cut s.table last).value
  let answer := solve w n
  unless s.cut == 8194 && last == 1 && final.cut == 8195 &&
      (localPeriod w n p final.cut).value == p && answer.value == final.cut &&
      answer.work ≤ 7893000*n do
    throw (IO.userError "unexpected residual interval or result")
  IO.println s!"Length {n}, jump {jump}, residual 1, leftmost cut {answer.value}."

def main : IO Unit := do
  exhaustive 2 12
  exhaustive 3 8
  partialJump
