import OMAStatements.S_mo_220107
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D h1 h2
  have hexp : Complex.exp ((Real.log 2 : ℂ) * Complex.I) ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hre := congr_arg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
       zero_mul, mul_zero, add_zero, zero_add,
      mul_one, sub_zero] at hre; norm_num at hre
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log 2 < 2 * Real.pi := by
      have hlt : Real.log 2 < 2 := by
        have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
        linarith
      have hpi := Real.pi_gt_three
      linarith
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
    have hn_lt : (n : ℝ) < 1 := by nlinarith
    have hn1 : (0 : ℤ) < n := by exact_mod_cast hn_pos
    have hn2 : n < 1 := by exact_mod_cast hn_lt
    omega
  have hsub : (B - D) * (Complex.exp ((Real.log 2 : ℂ) * Complex.I) - 1) = 0 := by
    linear_combination h2 - h1
  have hBD : B - D = 0 := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hexp)
  have hB : B = D := sub_eq_zero.mp hBD
  have hA : A = C := by linear_combination h1 - hBD
  exact ⟨hA, hB⟩
