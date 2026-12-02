import OMAStatements.S_arxiv_2509_06152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152.main := by
  constructor
  · intro s
    have hdup := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show 2 * (s / 2) = s by ring, show s / 2 + 1 / 2 = (s + 1) / 2 by ring] at hdup
    rw [mul_assoc, hdup]
    have hpow2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    have hmul : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      simpa using Complex.mul_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ 2) Real.pi_pos.le (-s)
    rw [hpow2, hmul]
    ring
  · have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, mul_comm,
        show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
    rw [h]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
