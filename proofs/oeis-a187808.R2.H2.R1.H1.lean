import OMAReductions.R_oeis_a187808_R2_H2_R1
import Mathlib

-- Step oeis-a187808.R2.H2.R1.H1: for 500 < n <= 640, a(n) > 0, and outside the listed exceptions some 0 < k < n makes 2k - 3, 2k + 3, n(n - k) - 1 and n(n + k) - 1 prime.

/-!
The reduction file already proves this step as the public theorem H1_holds.
This file cites it.
-/

theorem OMA.solution : OMA.R_oeis_a187808_R2_H2_R1.H1 := OMA.R_oeis_a187808_R2_H2_R1.H1_holds
