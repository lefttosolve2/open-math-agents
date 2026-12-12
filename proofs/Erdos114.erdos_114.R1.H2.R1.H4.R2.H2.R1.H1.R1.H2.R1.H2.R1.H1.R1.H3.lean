import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @para1lel

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro t ht
  let r := Real.sqrt (2 * Real.sqrt (1 + (1 - t^2) + (1 - t^2)^2) + 3 - t^2)
  have hr : t < r := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [ht.1, ht.2, Real.sqrt_nonneg (1 + (1 - t^2) + (1 - t^2)^2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact (show 0 < t + r from add_pos_of_nonneg_of_pos ht.1 (ht.1.trans_lt hr)).ne'
  · rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact sub_ne_zero.mpr hr.ne
  · intro h
    have ht0 : t = 0 := by
      simpa only [Complex.add_re, Complex.neg_re, Complex.I_mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, neg_zero, add_zero, neg_eq_zero] using congrArg Complex.re h
    have hy : 0 < Real.sqrt 3 * (1 - t^2) / r := by
      have hr0 : 0 < r := ht.1.trans_lt hr
      exact div_pos (mul_pos (by positivity) (by rw [ht0]; norm_num)) hr0
    apply hy.ne'
    simpa only [Complex.add_im, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, neg_zero, zero_add] using congrArg Complex.im h

