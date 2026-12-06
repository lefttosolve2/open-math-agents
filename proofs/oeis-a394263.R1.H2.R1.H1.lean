import OMAReductions.R_oeis_a394263_R1_H2_R1
import Mathlib

-- Step oeis-a394263.R1.H2.R1.H1: If 10 does not divide k, the first k digits of π cannot be uniform.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a394263_R1_H2_R1.H1 := OMA.R_oeis_a394263_R1_H2_R1.H1_holds
