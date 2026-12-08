import OMAStatements.S_mse_2739592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2739592.main := by
  refine ⟨10, 40, by norm_num, by norm_num, by norm_num, ⟨25, by norm_num⟩, ⟨20, ?_⟩, ⟨16, by norm_num⟩⟩
  rw [show ((10 : ℕ) : ℝ) * ((40 : ℕ) : ℝ) = ((20 : ℕ) : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by positivity)
