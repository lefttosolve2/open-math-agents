import OMAReductions.R_oeis_a247938_R1

-- Step oeis-a247938.R1.H1: hypothesis H1 of reduction oeis-a247938.R1
-- Credit: @DataCraftsmanAU
-- prime 5 = 11, and sigma(2^11 - 1) = sigma(23 * 89) = 24 * 90 = 2160 = 2048 * 135 / 128.

open OMA.S_oeis_a247938

theorem OMA.solution : OMA.R_oeis_a247938_R1.H1 := by
  show ratio 5 = 135 / 128
  unfold ratio prime
  rw [show (5 - 1 : ℕ) = 4 from rfl, Nat.nth_prime_four_eq_eleven]
  have hs : ArithmeticFunction.sigma 1 (2 ^ 11 - 1) = 2160 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide +kernel
  rw [hs]
  norm_num
