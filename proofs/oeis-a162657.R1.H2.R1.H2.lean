/-
Source: merged parent reduction
OMAReductions.R_oeis_a162657_R1
Reuses the upstream-proved sigma_eq theorem.
License: Apache-2.0.
-/

import OMAReductions.R_oeis_a162657_R1_H2_R1

/-!
The divisor sum equals the arithmetic-function sigma.
This is precisely the upstream-proved bridge.
-/

theorem OMA.solution : OMA.R_oeis_a162657_R1_H2_R1.H2 := by
  exact OMA.R_oeis_a162657_R1.sigma_eq
