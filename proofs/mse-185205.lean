import OMAStatements.S_mse_185205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_185205.main := by
  intro θ hs hc
  have h := Real.sin_sq_add_cos_sq θ
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
  have e1 : 1 / Real.sin θ / (Real.cos θ / Real.sin θ) = (Real.sin θ ^ 2 + Real.cos θ ^ 2) / Real.cos θ := by
    rw [h]
    first | (field_simp; done) | (field_simp; ring)
  have e2 : Real.cos θ / Real.sin θ / (1 / Real.sin θ) = Real.cos θ := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e1, e2]
  first | (field_simp; done) | (field_simp; ring)
