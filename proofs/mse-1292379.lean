import OMAStatements.S_mse_1292379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1292379.main := by
  intro x hc
  have hsc := Real.sin_sq_add_cos_sq x
  have hc2 : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h1 : Real.sin x + 1 ≠ 0 := by
    intro h
    apply hc2
    have hs : Real.sin x = -1 := by linarith
    rw [hs] at hsc
    nlinarith
  have h2 : Real.sin x - 1 ≠ 0 := by
    intro h
    apply hc2
    have hs : Real.sin x = 1 := by linarith
    rw [hs] at hsc
    nlinarith
  rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) hc2]
  linear_combination (-2 : ℝ) * hsc
