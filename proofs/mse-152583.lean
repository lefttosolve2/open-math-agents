import OMAStatements.S_mse_152583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_152583.main := by
  intro x hs
  have h := Real.sin_sq_add_cos_sq x
  rw [Real.cot_eq_cos_div_sin]
  calc Real.sin x + Real.sin x * (Real.cos x / Real.sin x) ^ 2
      = (Real.sin x ^ 2 + Real.cos x ^ 2) / Real.sin x := by
        first | (field_simp; done) | (field_simp; ring)
    _ = 1 / Real.sin x := by rw [h]
