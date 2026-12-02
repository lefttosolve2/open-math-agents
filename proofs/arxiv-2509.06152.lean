import OMAStatements.S_arxiv_2509_06152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152.main := by
  constructor
  · intro s
    have h := Complex.Gamma_mul_Gamma_add_half (s / 2)
    have e1 : (s + 1) / 2 = s / 2 + 1 / 2 := by ring
    have e2 : 2 * (s / 2) = s := by ring
    rw [e2] at h
    have h2 : (((2:ℝ):ℂ) * (Real.pi:ℂ)) ^ (-s) = ((2:ℝ):ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) :=
      Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le (-s)
    push_cast at h2
    have h3 : (2:ℂ) ^ (1 - s) = 2 * (2:ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
    rw [e1, mul_assoc, h, h2, h3]
    ring
  · have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
    have e : (1:ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have e3 : Real.pi * (1 / 3) = Real.pi / 3 := by ring
    rw [e, e3, Real.sin_pi_div_three] at h
    rw [mul_comm, h]
    have : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
