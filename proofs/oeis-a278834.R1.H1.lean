import OMAReductions.R_oeis_a278834_R1
import Mathlib

/-!
Step `oeis-a278834.R1.H1`.

A278834 on `n ≤ 25`: the digit sum of `fib n` minus `n` never exceeds `92` (its actual maximum
over this range is `8`). Each `Nat.fib n` and its decimal digit sum is evaluated literally and the
integer comparison is discharged by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := by
  intro n h25
  interval_cases n
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
