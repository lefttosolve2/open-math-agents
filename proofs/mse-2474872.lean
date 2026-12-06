import OMAStatements.S_mse_2474872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2474872.main := by
  intro A hs hsc
  have h1 := Real.sin_sq_add_cos_sq A
  generalize Real.sin A = s at h1 hs hsc ⊢
  generalize Real.cos A = c at h1 hsc ⊢
  have ht : 1 / s * s = 1 := one_div_mul_cancel hs
  have hden : (1 / s) ^ 2 + 2 * (c / s) ≠ 0 := by
    intro h0
    apply pow_ne_zero 2 hsc
    linear_combination s ^ 2 * h0 + h1 - (1 / s * s + 1 + 2 * c * s) * ht
  rw [div_eq_div_iff hden hsc]
  linear_combination (-2 * (1 / s) - 2 * c - 2 * s) * ht + 2 * (1 / s) * h1
