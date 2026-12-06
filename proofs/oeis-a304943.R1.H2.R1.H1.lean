import OMAReductions.R_oeis_a304943_R1_H2_R1
import Mathlib

-- Step oeis-a304943.R1.H2.R1.H1: for every n with 300 < n <= 450 some tribonacci number t < n makes n - t odd and squarefree.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a304943_R1_H2_R1.H1 := OMA.R_oeis_a304943_R1_H2_R1.H1_holds
