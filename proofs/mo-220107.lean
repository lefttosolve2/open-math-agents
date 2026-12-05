import OMAStatements.S_mo_220107

namespace OMA.P_mo_220107

theorem solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D h1 h2
  have hexp_ne : Complex.exp ((Real.log 2 : ℂ) * Complex.I) ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have him : Real.log 2 = (k : ℝ) * (2 * Real.pi) := by
      have h' := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, zero_add,
        sub_zero] at h'
      linarith
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log 2 < 2 * Real.pi := by
      have hlt1 : Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      linarith [Real.pi_gt_three]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      by_contra hle
      push_neg at hle
      have : (k : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
      linarith
    have hk_ge : (1 : ℤ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hk_pos
      omega
    have hk_ge_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hge : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by
      nlinarith [Real.pi_pos]
    linarith
  have hBD : (B - D) * (Complex.exp ((Real.log 2 : ℂ) * Complex.I) - 1) = 0 := by
    linear_combination h2 - h1
  have hB : B = D := sub_eq_zero.mp ((mul_eq_zero.mp hBD).resolve_right (sub_ne_zero.mpr hexp_ne))
  exact ⟨by linear_combination h1 - hB, hB⟩

end OMA.P_mo_220107

theorem OMA.solution : type_of% @OMA.S_mo_220107.main :=
  OMA.P_mo_220107.solution
