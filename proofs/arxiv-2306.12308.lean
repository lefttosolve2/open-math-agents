import OMAStatements.S_arxiv_2306_12308

-- Jia, Polyanskiy and Wu, Lemma 15. Statement by @unbowedgod.
-- Lean proof by @my-other-github-account.
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht hcap
  have hm : 1 ≤ M ^ 2 := by nlinarith [sq_nonneg (M-1)]
  rcases ht.eq_or_lt with rfl | ht
  · simp only [Real.sqrt_zero, Real.log_zero, zero_mul, sub_zero, zero_add]; nlinarith
  let x := Real.sqrt t
  have hx : 0 < x := Real.sqrt_pos.2 ht
  have hsq : x ^ 2 = t := Real.sq_sqrt ht.le
  have hl : Real.log t = 2 * Real.log x := by rw [← hsq, Real.log_pow]; norm_num
  by_cases hs : x ≤ 18
  · suffices h : t * Real.log t - t + 1 ≤ 9 * (x-1)^2 by
      exact h.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (x-1))])
    rw [hl, ← hsq]
    by_cases h4 : x ≤ 4
    · have L := Real.log_le_sub_one_of_pos hx
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr L), mul_nonneg (sub_nonneg.mpr h4) (sq_nonneg (x-1))]
    · have he : (18:ℝ) ≤ Real.exp 3 := by
        rw [show (3:ℝ) = ((3:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have h : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (18:ℝ) ≤ (2.7:ℝ)^3 := by norm_num
             _ ≤ _ := by gcongr
      have L := (Real.log_le_iff_le_exp hx).2 (hs.trans he)
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr L), mul_nonneg (show 0 ≤ x-4 by linarith) (show 0 ≤ 4*x-2 by linarith)]
  · have L := (Real.log_le_iff_le_exp ht).2 hcap
    have hb : 8 * x^2 ≤ 9 * (x-1)^2 := by nlinarith [mul_nonneg (show 0 ≤ x-18 by linarith) hx.le]
    have H := mul_le_mul_of_nonneg_left hb (sq_nonneg M)
    change _ ≤ 9*M^2*(x-1)^2
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr L), show 1 ≤ t by nlinarith [sq_nonneg (x-1)], show t * (8*M^2) = M^2*(8*x^2) by rw [hsq]; ring]
