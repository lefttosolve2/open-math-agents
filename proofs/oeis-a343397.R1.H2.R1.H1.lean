import OMAReductions.R_oeis_a343397_R1_H2_R1
import Mathlib

-- Step oeis-a343397.R1.H2.R1.H1: every n with 200 < n <= 350 is 2^x + floor(y^2 / 3) + floor(z^2 / 4) with x, y, z > 0.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a343397_R1_H2_R1.H1 := OMA.R_oeis_a343397_R1_H2_R1.H1_holds
