import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a023887.R1.H2.R1.H2.R1.H1.R1.H1: sigma_625(625) = Phi_5(x) with x = 5 ^ 625 = 5 y ^ 2 has the Aurifeuillean factor x ^ 2 + 3 x + 1 - 5 y (x + 1), y = 5 ^ 312; the divisibility is checked by the kernel.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1.H1 := by
  show ¬ (ArithmeticFunction.sigma ((5 : ℕ) ^ (5 - 1)) ((5 : ℕ) ^ (5 - 1))).Prime
  rw [ArithmeticFunction.sigma_apply]
  refine Nat.not_prime_of_dvd_of_lt (m := (5 ^ 625) ^ 2 + 3 * 5 ^ 625 + 1 - 5 * 5 ^ 312 * (5 ^ 625 + 1)) ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
