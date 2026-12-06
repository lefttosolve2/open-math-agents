import OMAReductions.R_oeis_a127441_R1_H2_R1
import Mathlib

-- Step oeis-a127441.R1.H2.R1.H1: for every n with 116 < n <= 266 there is a prime p > n with (p - n)^2 <= n.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a127441_R1_H2_R1.H1 := OMA.R_oeis_a127441_R1_H2_R1.H1_holds
