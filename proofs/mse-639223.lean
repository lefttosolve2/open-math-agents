import OMAStatements.S_mse_639223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_639223.main := by
  intro x a b ha hb h
  have hsc := Real.sin_sq_add_cos_sq x
  have hab : 0 < a + b := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne', div_eq_div_iff (mul_pos ha hb).ne' hab.ne'] at h
  have h2 : (Real.sin x ^ 2 * (a + b) - a) ^ 2 = 0 := by
    have hc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
    rw [show Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 by ring,
      show Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 by ring, hc] at h
    linear_combination h
  have h3 : Real.sin x ^ 2 * (a + b) = a := by
    have h5 := (pow_eq_zero_iff two_ne_zero).mp h2
    linarith
  have h4 : Real.cos x ^ 2 * (a + b) = b := by
    linear_combination (a + b) * hsc - h3
  rw [div_add_div _ _ (pow_pos ha 2).ne' (pow_pos hb 2).ne',
    div_eq_div_iff (mul_pos (pow_pos ha 2) (pow_pos hb 2)).ne' (pow_pos hab 2).ne']
  linear_combination Real.sin x ^ 2 * b ^ 2 * (Real.sin x ^ 2 * (a + b) + a) * h3
    + Real.cos x ^ 2 * a ^ 2 * (Real.cos x ^ 2 * (a + b) + b) * h4 + a ^ 2 * b ^ 2 * hsc
