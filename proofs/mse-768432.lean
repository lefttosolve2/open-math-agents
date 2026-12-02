import OMAStatements.S_mse_768432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_768432.main := by
  have hc : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have h5 : (2.2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hc08 : (0.8 : ℝ) < Real.cos (Real.pi / 5) := by rw [hc]; linarith
  have hs : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 5)
  have hc2 : (0.64 : ℝ) < Real.cos (Real.pi / 5) ^ 2 := by nlinarith
  have hc4 : (0.4096 : ℝ) < Real.cos (Real.pi / 5) ^ 4 := by nlinarith
  have key : Real.sin (Real.pi / 5) ^ 2 < (Real.cos (Real.pi / 5) * Real.cos (Real.pi / 5)) ^ 2 := by nlinarith
  have hlt : Real.sin (Real.pi / 5) < Real.cos (Real.pi / 5) * Real.cos (Real.pi / 5) := by
    by_contra hge
    push_neg at hge
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Real.cos (Real.pi / 5)) (by linarith : (0 : ℝ) < Real.cos (Real.pi / 5))]
  rw [gt_iff_lt, Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
  exact hlt
