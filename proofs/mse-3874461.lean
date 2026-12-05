import OMAStatements.S_mse_3874461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3874461.main := by
  intro n
  rw [← Int.isCoprime_iff_gcd_eq_one]
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
  refine ⟨-(n * k) - (n ^ 2 - n + 1) + 2, n * k, ?_⟩
  linear_combination (-(n * (n - 1))) * hk
