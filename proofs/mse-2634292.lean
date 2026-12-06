import OMAStatements.S_mse_2634292
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2634292.main := by
  intro x y z hx1 hx2 hy1 hy2 hz1 hz2 h
  have hz : Real.sin (Real.arcsin z) = Real.cos (Real.arcsin x + Real.arcsin y) := by
    rw [show Real.arcsin z = Real.pi / 2 - (Real.arcsin x + Real.arcsin y) by linarith, Real.sin_pi_div_two_sub]
  rw [Real.sin_arcsin hz1 hz2, Real.cos_add, Real.cos_arcsin, Real.cos_arcsin,
    Real.sin_arcsin hx1 hx2, Real.sin_arcsin hy1 hy2] at hz
  have hsx := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - x ^ 2 by nlinarith)
  have hsy := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - y ^ 2 by nlinarith)
  linear_combination (z + x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) * hz + Real.sqrt (1 - y ^ 2) ^ 2 * hsx + (1 - x ^ 2) * hsy
