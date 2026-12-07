import OMAStatements.S_mse_25359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_25359.main := by
  intro A hs hc hsc
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
  have h1 : Real.cos A - Real.sin A ≠ 0 := sub_ne_zero.mpr (Ne.symm hsc)
  have h2 : Real.sin A - Real.cos A ≠ 0 := sub_ne_zero.mpr hsc
  have e1 : 1 - Real.sin A / Real.cos A = (Real.cos A - Real.sin A) / Real.cos A := by
    first | (field_simp; done) | (field_simp; ring)
  have e2 : 1 - Real.cos A / Real.sin A = (Real.sin A - Real.cos A) / Real.sin A := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e1, e2, div_div_eq_mul_div, div_div_eq_mul_div, div_add_div _ _ h1 h2,
    div_eq_iff (mul_ne_zero h1 h2)]
  ring
