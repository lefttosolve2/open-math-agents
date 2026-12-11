import OMAStatements.S_mse_2258319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2258319.main := by
  intro x y hxy
  rw [Real.cos_sub_cos]
  have h1 : |Real.sin ((y + x) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hne : (y - x) / 2 ≠ 0 := by
    intro h
    apply hxy
    linarith
  have h2 : |Real.sin ((y - x) / 2)| < |(y - x) / 2| := Real.abs_sin_lt_abs hne
  have h3 : |x - y| = 2 * |(y - x) / 2| := by
    rw [abs_div, abs_two, abs_sub_comm x y]
    ring
  rw [abs_mul, abs_mul, abs_neg, abs_two, h3]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg (Real.sin ((y - x) / 2))), abs_nonneg (Real.sin ((y + x) / 2))]
