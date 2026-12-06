import OMAReductions.R_oeis_a062251_R1_H2_R1
import Mathlib

-- Step oeis-a062251.R1.H2.R1.H1: for every n with 100 < n <= 250 there are primes p, q with p + 1 = n (q + 1).

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a062251_R1_H2_R1.H1 := OMA.R_oeis_a062251_R1_H2_R1.H1_holds
