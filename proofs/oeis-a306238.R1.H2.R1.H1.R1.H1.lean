import OMAReductions.R_oeis_a306238_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a306238.R1.H2.R1.H1.R1.H1: Every n with 13 ≤ n ≤ 80 has an odd factorial quotient at most 3n.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a306238_R1_H2_R1_H1_R1.H1 := OMA.R_oeis_a306238_R1_H2_R1_H1_R1.H1_holds
