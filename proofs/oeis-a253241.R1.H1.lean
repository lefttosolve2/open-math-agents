import OMAReductions.R_oeis_a253241_R1
import Mathlib

/-!
Step `oeis-a253241.R1.H1`.

The base-12 reverse-and-add orbit of `237` reaches no palindrome in its first 25 iterations.
Each iterate stays below `2.5 * 10 ^ 15`, so `step^[k] 237` and its base-12 digit reversal are
evaluated literally and the disequality is discharged by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a253241_R1.H1 := by
  intro k h25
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
