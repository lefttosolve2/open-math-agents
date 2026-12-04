import OMAStatements.S_mse_978222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_978222.main := by
  refine ⟨by norm_num, ?_⟩
  rw [show 2 ^ 10 + 5 ^ 12 = 16657 * 14657 by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)
