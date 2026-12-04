import OMAReductions.R_oeis_a360587_R1
import Mathlib

/-!
Step `oeis-a360587.R1.H1`.

A360587 on `1 ≤ k ≤ 40`: the product of the 31 consecutive integers `k, ..., k + 30` always
contains the digit `2` in base 10. Each case evaluates the product and its digit list literally,
discharged by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a360587_R1.H1 := by
  intro k h1 h40
  interval_cases k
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
