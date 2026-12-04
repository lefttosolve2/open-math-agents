import OMAReductions.R_oeis_a205649_R1
import Mathlib

/-!
Step `oeis-a205649.R1.H1`.

A205649 restricted to `B ≤ 28`: the twin prime pair `(24159191039, 24159191039 + 2)` has binary Hamming
distance `29`, which exceeds every such `B`. Both primality tests and the Hamming distance
are literal computations discharged by `decide`; the final comparison is `omega`.
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a205649_R1.H1 := by
  intro B hB
  refine ⟨24159191039, ?_, ?_, ?_⟩
  · decide
  · decide
  · have hd : OMA.S_oeis_a205649.hammingDist2 24159191039 (24159191039 + 2) = 29 := by decide
    omega
