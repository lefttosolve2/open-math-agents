import OMAReductions.R_oeis_a223732_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a223732.R1.H2.R1.H2.R1.H1: No term in (3000, 4500] is congruent to 1 (mod 4).

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R1_H2_R1.H1 := OMA.R_oeis_a223732_R1_H2_R1_H2_R1.H1_holds
