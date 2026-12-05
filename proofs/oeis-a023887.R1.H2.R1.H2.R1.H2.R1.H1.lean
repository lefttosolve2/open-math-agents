import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a023887.R1.H2.R1.H2.R1.H2.R1.H1: 1 + 3 ^ 9 + 3 ^ 18 = 387440173 is divisible by 109.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1.H1 := by
  show ¬ (∑ j ∈ Finset.range 3, (3 : ℕ) ^ (j * 3 ^ (3 - 1))).Prime
  refine Nat.not_prime_of_dvd_of_lt (m := 109) ?_ (by norm_num) ?_
  · decide +kernel
  · decide +kernel
