import OMAReductions.R_oeis_a072341_R1_H2_R1
import Mathlib

-- Step oeis-a072341.R1.H2.R1.H1: for every n with 60 < n <= 210 some k <= n makes k sigma(n) + 1 prime.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a072341_R1_H2_R1.H1 := OMA.R_oeis_a072341_R1_H2_R1.H1_holds
