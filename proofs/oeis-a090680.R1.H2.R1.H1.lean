import OMAReductions.R_oeis_a090680_R1_H2_R1
import Mathlib

-- Step oeis-a090680.R1.H2.R1.H1: for every n with 100 < n <= 250 there is a prime p with n < p < n + A033677(n).

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a090680_R1_H2_R1.H1 := OMA.R_oeis_a090680_R1_H2_R1.H1_holds
