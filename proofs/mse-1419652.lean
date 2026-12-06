import OMAStatements.S_mse_1419652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1419652.main := by
  intro A B C h
  have hC : C = Real.pi - (A + B) := by linarith
  subst hC
  rw [Real.cos_pi_sub, Real.cos_add]
  have h1 := Real.sin_sq_add_cos_sq A
  have h2 := Real.sin_sq_add_cos_sq B
  have e : Real.cos A ^ 2 + Real.cos B ^ 2 + (-(Real.cos A * Real.cos B - Real.sin A * Real.sin B)) ^ 2 - 3 / 4
      = (-(Real.cos A * Real.cos B - Real.sin A * Real.sin B)
          - (Real.cos A * Real.cos B + Real.sin A * Real.sin B) / 2) ^ 2
        + (Real.sin A * Real.cos B - Real.cos A * Real.sin B) ^ 2 / 4 := by
    linear_combination (3 / 4 * (Real.sin B ^ 2 + Real.cos B ^ 2 - 1) + 3 / 4 - Real.cos B ^ 2) * h1
      + (3 / 4 - Real.cos A ^ 2) * h2
  nlinarith [sq_nonneg (-(Real.cos A * Real.cos B - Real.sin A * Real.sin B)
          - (Real.cos A * Real.cos B + Real.sin A * Real.sin B) / 2),
    sq_nonneg (Real.sin A * Real.cos B - Real.cos A * Real.sin B)]
