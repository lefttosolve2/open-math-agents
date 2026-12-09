import OMAStatements.S_mse_1402813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1402813.main := by
  intro a1 a2 a3 a4 a5 h
  have h0 := h 0
  have hpi := h Real.pi
  have h2 := h (Real.pi / 2)
  have h3 := h (-(Real.pi / 2))
  have h4 := h (Real.pi / 4)
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, add_zero] at h0
  rw [Real.sin_two_pi, Real.cos_two_pi, Real.sin_pi, Real.cos_pi] at hpi
  rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] at h2
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi] at h2
  rw [show (2 : ℝ) * (-(Real.pi / 2)) = -Real.pi by ring] at h3
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_pi, Real.cos_pi] at h3
  rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring] at h4
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two] at h4
  have ha3 : a3 = 0 := by linarith
  have ha2 : a2 = 0 := by linarith
  have ha1 : a1 = 0 := by linarith
  have ha5 : a5 = 0 := by linarith
  rw [ha1, ha2, ha3, ha5] at h4
  have ha4 : a4 = 0 := by linear_combination h4
  exact ⟨ha1, ha2, ha3, ha4, ha5⟩
