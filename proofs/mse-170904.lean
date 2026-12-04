import OMAStatements.S_mse_170904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_170904.main := by
  intro A hs hc
  rw [Real.cot_eq_cos_div_sin]
  have e : (1 - Real.cos A) * (1 + 1 / Real.cos A) * (Real.cos A / Real.sin A) = (1 - Real.cos A ^ 2) / Real.sin A := by
    field_simp
    ring
  rw [e, ← Real.sin_sq, pow_two, mul_div_assoc, div_self hs, mul_one]
