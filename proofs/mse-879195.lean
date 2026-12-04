import OMAStatements.S_mse_879195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_879195.main := by
  intro x hs hc
  have hs2 : Real.sin x * (1 / Real.sin x) = 1 := mul_one_div_cancel hs
  have hc2 : 0 < Real.cos x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
  have hd1 : Real.cos x / Real.sin x ≠ 0 := div_ne_zero hc hs
  have hd2 : 1 / Real.sin x + 1 ≠ 0 := by
    intro h
    have h1 : Real.sin x * (1 / Real.sin x + 1) = 0 := by rw [h, mul_zero]
    have h2 : Real.sin x = -1 := by linear_combination h1 - hs2
    have h3 := Real.sin_sq_add_cos_sq x
    rw [h2] at h3
    nlinarith
  rw [div_eq_div_iff hd1 hd2]
  linear_combination (-(1 / Real.sin x) ^ 2) * Real.sin_sq_add_cos_sq x + (Real.sin x * (1 / Real.sin x) + 1) * hs2
