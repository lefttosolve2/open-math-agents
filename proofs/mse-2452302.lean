import OMAStatements.S_mse_2452302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2452302.main := by
  intro h
  apply h 11 ⟨by norm_num, ?_⟩ (by norm_num)
  rw [show 2 ^ 11 - 1 = 23 * 89 by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)
