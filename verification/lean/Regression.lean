import Main
import StandaloneLocal

/-!
# Optional executable regressions

Run `python3 check.py --stress`. These tests exercise the evaluator on
small words and two partial jumps at the paper's quantization setting.
The general proofs do not use the results of this program.
-/

open Leftmost Leftmost.PrimitiveOps Leftmost.TimedScan

private def exhaustive (radix limit : Nat) : IO Unit := do
  let mut count := 0
  let mut cuts := 0
  for n in [1:limit+1] do
    for code in [:radix^n] do
      let w := fun i => code / radix^i % radix
      let p := globalPeriod w n
      unless (period w n).value == p &&
          (p == 1 || (longest w n p).value == repeatLength w n p) do
        throw (IO.userError s!"preprocessing at radix {radix}, length {n}, code {code}")
      let mut expected := n+1
      for i in [:n+1] do
        let d := mu w n i
        let cached := localPeriod w n p i
        let fresh := standaloneLocal w n i
        unless cached.value == d && cached.work ≤ 54*d &&
            fresh.value == d && fresh.work ≤ 142*d do
          throw (IO.userError s!"local period at radix {radix}, length {n}, code {code}, cut {i}")
        if d == p then expected := min expected i
        cuts := cuts + 1
      let result := solve w n
      unless result.value == expected && result.work ≤ 7893000*n do
        throw (IO.userError s!"failure at radix {radix}, length {n}, code {code}")
      count := count + 1
  IO.println s!"Checked {count} words over {radix} symbols through length {limit}, {cuts} cuts."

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

/-- 1111 C C 111 with A = 0^1023 1, B = A A 1 and C = B B 1. -/
private def nested (i : Nat) : Bool :=
  if i < 4 ∨ 8202 ≤ i then true
  else
    let c := (i-4) % 4099
    let b := c % 2049
    c == 4098 || b == 2048 || b % 1024 == 1023

/-- A cached jump of weight D skips the proposed target of weight a.
The residual is bounded by the quantum of D. The smaller quantum of a
applies only when that event is actually visited and hits its target. -/
private def skipped : IO Unit := do
  let n := 8205
  let p := (period nested n).value
  let weight := fun j => (localPeriod nested n p j).value
  let endpoint := fun j d => (extensionCall nested n j d).value
  let threshold := fun H d => seek (fun j => d ≤ weight j) (H+1) (n-H)
  let mut s := (startCall nested n p).value
  unless p == 8201 && s.cut == 5 do throw (IO.userError "unexpected period or initial cut")
  for expected in [1027, 1029, 2051, 2054, 3076, 4100, 4104, 5126] do
    s := (stepCall nested n p s.cut s.table (weight s.cut)).value
    unless s.cut == expected do throw (IO.userError "unexpected scan prefix")
  let v := s.cut
  let a := weight v
  let V := endpoint v a
  s := (stepCall nested n p v s.table a).value
  unless a == 1024 && V == 5127 && s.cut == 5128 && weight s.cut == 1 do
    throw (IO.userError "unexpected pending event")
  s := (stepCall nested n p s.cut s.table 1).value
  let i := s.cut
  let D := weight i
  let H := endpoint i D
  let src := (sourceCall nested n i D (readSlot s.table)).value
  unless i == 6150 && threshold V a == i && D == 2049 && H == 6152 &&
      src == some (a, V) && 2*a ≤ D && 3*D < 7*a do
    throw (IO.userError "unexpected threshold event")
  let G := target V H D
  let h := G - 1
  let N := threshold H D
  unless G == 7176 && G+a ≤ H+D && H < h && weight h == a && endpoint h a == G &&
      N == 8199 && threshold G a == N do
    throw (IO.userError "unexpected skipped event or common threshold")
  let saved := (readSlot s.table (bucket D)).saved
  let jump := (jumpCall nested n D H i saved).value
  s := (stepCall nested n p i s.table D).value
  let q := s.cut
  unless jump == 2046 && q == H+jump && G < q && quantum a == 1 && quantum D == 2 &&
      N-q == quantum a && N-q < quantum D && weight q == 1 && weight N == p &&
      (stepCall nested n p q s.table 1).value.cut == N && (solve nested n).value == N do
    throw (IO.userError "unexpected residual after skipping a target")
  IO.println s!"Length {n}, skipped endpoint {G}, jump {jump}, residual {N-q}, cut {N}."

def main : IO Unit := do
  exhaustive 2 12
  exhaustive 3 8
  partialJump
  skipped
