import OMAReductions.R_oeis_a338686_R1_H2_R1
import Mathlib

-- Step oeis-a338686.R1.H2.R1.H1: every n with 200 < n <= 350 is x^5 + y^2 + floor(z^2 / 7) with y >= 1, z >= 2.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a338686_R1_H2_R1.H1 := OMA.R_oeis_a338686_R1_H2_R1.H1_holds
