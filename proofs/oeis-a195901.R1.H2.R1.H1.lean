import OMAReductions.R_oeis_a195901_R1_H2_R1
import Mathlib

-- Step oeis-a195901.R1.H2.R1.H1: for every n with 150 < n <= 300 some k < n coprime to n has all quotients at most 5.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a195901_R1_H2_R1.H1 := OMA.R_oeis_a195901_R1_H2_R1.H1_holds
