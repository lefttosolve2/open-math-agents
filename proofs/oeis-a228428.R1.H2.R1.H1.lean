import OMAReductions.R_oeis_a228428_R1_H2_R1
import Mathlib

-- Step oeis-a228428.R1.H2.R1.H1: for every n with 300 < n <= 450 there are x, y > 0 with x + y = n and P(99, x) + P(100, y) prime.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a228428_R1_H2_R1.H1 := OMA.R_oeis_a228428_R1_H2_R1.H1_holds
