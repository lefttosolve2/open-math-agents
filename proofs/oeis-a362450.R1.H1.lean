import OMAReductions.R_oeis_a362450_R1
import Mathlib

/-!
Step `oeis-a362450.R1.H1`.

The Gilbreath array of the divisor function: the leading entry `T n 0` is `0` or `1` for every
`n ≤ 8`. The recursion expands to at most `2 ^ 8` divisor-count leaves, so each case is a literal
computation discharged by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  intro n h8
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
