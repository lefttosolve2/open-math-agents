import OMAStatements.S_mse_1970511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1970511.main := by
  intro A B C hs hc
  have e : ∀ x : ℝ, Real.cos (3 * x) = Real.cos x ^ 3 - 3 * Real.cos x * Real.sin x ^ 2 := by
    intro x
    rw [Real.cos_three_mul]
    linear_combination (3 * Real.cos x) * Real.sin_sq_add_cos_sq x
  rw [e A, e B, e C]
  simp only [Real.cos_add, Real.sin_add]
  have hx : Real.cos C = -Real.cos A - Real.cos B := by linarith
  have hy : Real.sin C = -Real.sin A - Real.sin B := by linarith
  rw [hx, hy]
  ring
