import OMAStatements.S_mo_116177

open OMA.S_mo_116177

lemma circle_log_term (x t : ℝ) (k m : ℕ) :
    (Complex.log (Complex.exp ((x : ℂ) + (t : ℂ) * Complex.I) ^ k + (m : ℂ))).re ≤
    (Complex.log (Complex.exp (x : ℂ) ^ k + (m : ℂ))).re := by
  let z := Complex.exp ((x : ℂ) + (t : ℂ) * Complex.I)
  have hz : ‖z‖ = Real.exp x := by
    simp [z, Complex.norm_exp, Complex.add_re, Complex.mul_I_re]
  have he : Complex.exp (x : ℂ) ^ k + (m : ℂ) =
      ((Real.exp x ^ k + (m : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_natCast]
  rw [Complex.log_re, Complex.log_re, he, Complex.norm_of_nonneg (by positivity)]
  change Real.log ‖z ^ k + (m : ℂ)‖ ≤ Real.log (Real.exp x ^ k + (m : ℝ))
  by_cases h : z ^ k + (m : ℂ) = 0
  · have hm : m ≠ 0 := by
      intro h0
      subst m
      simpa [z, Complex.exp_ne_zero] using h
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
    rw [h, norm_zero, Real.log_zero]
    exact Real.log_nonneg (hm'.trans (le_add_of_nonneg_left (by positivity)))
  · apply Real.log_le_log (norm_pos_iff.mpr h)
    calc
      ‖z ^ k + (m : ℂ)‖ ≤ ‖z ^ k‖ + ‖(m : ℂ)‖ := norm_add_le _ _
      _ = Real.exp x ^ k + (m : ℝ) := by rw [Complex.norm_pow, hz, Complex.norm_natCast]

theorem OMA.solution : type_of% @OMA.S_mo_116177.main := by
  intro y hy alpha ha
  apply Filter.Eventually.of_forall
  intro n theta
  simp only [H, Complex.re_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact circle_log_term (xi alpha n) theta k (k - 1)
