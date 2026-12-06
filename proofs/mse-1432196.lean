import OMAStatements.S_mse_1432196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1432196.main := by
  intro θ
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 : (Real.sin θ + Real.cos θ) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (Real.sin θ - Real.cos θ)]
  have h3 : |Real.sin θ + Real.cos θ| ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h2
  exact abs_le.mp h3
