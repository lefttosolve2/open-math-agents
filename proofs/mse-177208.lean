import OMAStatements.S_mse_177208
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_177208.main := by
  intro A B C h
  have hC : C = Real.pi - (A + B) := by linarith
  rw [hC, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add, Real.cos_add]
  have e1 := Real.sin_sq_add_cos_sq A
  have e2 := Real.sin_sq_add_cos_sq B
  first
    | linear_combination (-(Real.sin A) ^ 2) * e2 + (-(Real.sin B) ^ 2) * e1
    | linear_combination ((Real.sin A) ^ 2) * e2 + ((Real.sin B) ^ 2) * e1
    | nlinarith [e1, e2]
