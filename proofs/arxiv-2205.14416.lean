import OMAStatements.S_arxiv_2205_14416

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw hd
  let a := (q : ℂ) + z
  let b := (q : ℂ) + w
  have hqa : q ≤ a.re := by simp [a]; linarith
  have hqb : q ≤ b.re := by simp [b]; linarith
  have hab : ‖b - a‖ ≤ q := by
    have he : b - a = -(z - w) := by dsimp [a, b]; ring
    rw [he, norm_neg]
    exact hd
  have hqan : q ≤ ‖a‖ :=
    hqa.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hbn : ‖b‖ ≤ 2 * ‖a‖ := calc
    ‖b‖ = ‖(b - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖b - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ 2 * ‖a‖ := by linarith
  have hra : a.re ≤ 2 * b.re := by
    have hp := (neg_le_of_abs_le ((Complex.abs_re_le_norm (b - a)).trans hab))
    rw [Complex.sub_re] at hp
    linarith
  have han : 0 < ‖a‖ := hq.trans_le hqan
  have hbp : 0 < b.re := hq.trans_le hqb
  have hbp' : 0 < ‖b‖ := hbp.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  change (1 / a).re ≤ 8 * (1 / b).re
  rw [one_div, one_div, Complex.inv_re, Complex.inv_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, ← mul_div_assoc]
  apply (div_le_div_iff₀ (sq_pos_of_pos han) (sq_pos_of_pos hbp')).mpr
  have hs : ‖b‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 := by nlinarith [sq_nonneg (2 * ‖a‖ - ‖b‖),
    (mul_nonneg (sub_nonneg.mpr hbn) (show 0 ≤ 2 * ‖a‖ + ‖b‖ by positivity))]
  calc
    a.re * ‖b‖ ^ 2 ≤ (2 * b.re) * ‖b‖ ^ 2 := mul_le_mul_of_nonneg_right hra (sq_nonneg _)
    _ ≤ (2 * b.re) * (4 * ‖a‖ ^ 2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring
