import OMAStatements.S_mse_1736067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1736067.main := by
  rintro A B C ⟨k, hk⟩ ⟨m, hm⟩ ⟨c, hc⟩ n
  obtain ⟨w, hw⟩ := Int.even_mul_pred_self n
  refine ⟨k * w + m * n + c, ?_⟩
  have hw' : (n : ℝ) * ((n : ℝ) - 1) = (w : ℝ) + w := by exact_mod_cast hw
  push_cast
  linear_combination A * hw' + (w : ℝ) * hk + (n : ℝ) * hm + hc
