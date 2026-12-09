import OMAStatements.S_mse_2009134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2009134.main := by
  intro x a b ha hb hab h
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  rw [show Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 by ring, show Real.cos x ^ 4 = (Real.cos x ^ 2) ^ 2 by ring] at h
  rw [show Real.sin x ^ 8 = (Real.sin x ^ 2) ^ 4 by ring, show Real.cos x ^ 8 = (Real.cos x ^ 2) ^ 4 by ring]
  generalize Real.sin x ^ 2 = s at h hsc ⊢
  generalize Real.cos x ^ 2 = c at h hsc ⊢
  have e1 : s ^ 2 / a * a = s ^ 2 := div_mul_cancel₀ _ ha
  have e2 : c ^ 2 / b * b = c ^ 2 := div_mul_cancel₀ _ hb
  have e3 : 1 / (a + b) * (a + b) = 1 := one_div_mul_cancel hab
  have h' : (s ^ 2 * b + c ^ 2 * a) * (a + b) = a * b := by
    linear_combination (a * b * (a + b)) * h - b * (a + b) * e1 - a * (a + b) * e2 + a * b * e3
  have hkey : (s * b - c * a) ^ 2 = 0 := by
    linear_combination h' - a * b * (s + c + 1) * hsc
  have hsb : s * b - c * a = 0 := (pow_eq_zero_iff two_ne_zero).mp hkey
  have hs' : s * (a + b) = a := by linear_combination hsb + a * hsc
  have hc' : c * (a + b) = b := by linear_combination -hsb + b * hsc
  have es : s = a / (a + b) := (eq_div_iff hab).mpr hs'
  have ec : c = b / (a + b) := (eq_div_iff hab).mpr hc'
  rw [es, ec]
  first
  | (field_simp; ring)
  | field_simp
