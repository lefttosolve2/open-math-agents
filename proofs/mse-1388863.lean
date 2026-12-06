import OMAStatements.S_mse_1388863
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1388863.main := by
  intro x y hx1 hx2 hy1 hy2 h
  have h1 : Real.arcsin y = Real.pi / 2 - Real.arcsin x := by linarith
  have h2 : y = Real.cos (Real.arcsin x) := by
    rw [← Real.sin_arcsin hy1 hy2, h1, Real.sin_pi_div_two_sub]
  have h3 : 0 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (by linarith : (0 : ℝ) ≤ 1 + x)]
  rw [h2, Real.cos_arcsin, Real.sq_sqrt h3]
  ring
