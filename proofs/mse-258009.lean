import OMAStatements.S_mse_258009
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_258009.main := by
  intro n
  have h := add_pow (2 : ℕ) 1 n
  rw [show (3 : ℕ) ^ n = (2 + 1) ^ n by norm_num, h]
  exact Finset.sum_congr rfl (fun m _ => by simp [mul_comm])
