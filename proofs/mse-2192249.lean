import OMAStatements.S_mse_2192249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2192249.main := by
  refine ⟨by norm_num, ?_⟩
  rw [show (10 ^ 91 - 1) / 9 = 1111111 * ((10 ^ 91 - 1) / 9999999) by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)
