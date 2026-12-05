import OMAStatements.S_mo_247882
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  refine ⟨?_, by norm_num⟩
  intro x y u v hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
  have h1 : (x - u) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (x - u)) (by linarith : (0:ℝ) ≤ 1 + (x - u))]
  have h2 : (y - v) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (y - v)) (by linarith : (0:ℝ) ≤ 1 + (y - v))]
  linarith
