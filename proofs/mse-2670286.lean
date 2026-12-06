import OMAStatements.S_mse_2670286
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2670286.main := by
  intro A B C h
  have e : Matrix.det !![1, Real.cos C, Real.cos B; Real.cos C, 1, Real.cos A; Real.cos B, Real.cos A, 1]
      = 1 + 2 * Real.cos A * Real.cos B * Real.cos C - Real.cos A ^ 2 - Real.cos B ^ 2 - Real.cos C ^ 2 := by
    simp [Matrix.det_fin_three] <;> ring
  have hc : Real.cos C = Real.cos A * Real.cos B - Real.sin A * Real.sin B := by
    rw [show C = -(A + B) by linarith, Real.cos_neg, Real.cos_add]
  rw [e, hc]
  linear_combination (-(Real.sin B) ^ 2) * Real.sin_sq_add_cos_sq A + (Real.cos A ^ 2 - 1) * Real.sin_sq_add_cos_sq B
