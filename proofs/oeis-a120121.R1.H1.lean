import OMAReductions.R_oeis_a120121_R1
import Mathlib

open OMA.S_oeis_a120121

-- `139968` satisfies the digit equation: the digits of `139968` have product `11664` and sum `36`,
-- whose product is `419904 = 2 ^ 6 * 3 ^ 8`, and `419904 * (1 / 2) * (2 / 3) = 139968`.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a120121_R1.H1 := by
  unfold OMA.R_oeis_a120121_R1.H1 OMA.S_oeis_a120121.IsDigitTotientFixedPoint
  simp only [Set.mem_ofPred_eq]
  decide
