import OMAStatements.S_arxiv_2306_12308

lemma OMA.keypoly (w : ℝ) (hw1 : 1 ≤ w) (h18 : w ^ 4 ≤ 18) : 4 * w ^ 8 ≤ (w + 1) * (w ^ 2 + 1) * (5 * w ^ 4 - 4) := by
  have hb : w ≤ 2.06 := by nlinarith [sq_nonneg (w - 2.06), sq_nonneg (w+2.06), sq_nonneg (w^2 - 2.06^2)]
  have a := mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hb)
  have w0 : 0 ≤ w := by linarith
  nlinarith [mul_nonneg a w0, mul_nonneg a (pow_nonneg w0 2), mul_nonneg a (pow_nonneg w0 3),
    mul_nonneg a (pow_nonneg w0 4), mul_nonneg a (pow_nonneg w0 5), mul_nonneg a (pow_nonneg w0 6),
    mul_nonneg a (pow_nonneg w0 7), pow_nonneg (sub_nonneg.mpr hw1) 2, mul_nonneg (sub_nonneg.mpr hw1) w0]

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht hte
  rcases eq_or_lt_of_le ht with h0 | htpos
  · subst h0; simp; nlinarith
  set s := Real.sqrt t with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr htpos
  have hts : t = s ^ 2 := (Real.sq_sqrt ht).symm
  have hlogt : Real.log t = 2 * Real.log s := by
    rw [hts, Real.log_pow]; push_cast; ring
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  rw [hlogt, hts]
  rcases le_or_gt s 1 with hs1 | hs1
  · have hl := Real.log_le_sub_one_of_pos hspos
    have h1 : s ^ 2 * (2 * Real.log s) - s ^ 2 + 1 ≤ 3 * (s - 1) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2 * s ^ 2), sq_nonneg (s-1)]
    nlinarith [sq_nonneg (s - 1)]
  rcases le_or_gt s 18 with hs18 | hs18
  · set w := Real.sqrt (Real.sqrt s) with hw
    have hss : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
    have hw4 : s = w ^ 4 := by
      have : w ^ 2 = Real.sqrt s := Real.sq_sqrt hss
      have : Real.sqrt s ^ 2 = s := Real.sq_sqrt hspos.le
      nlinarith
    have hwpos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hspos)
    have hlogs : Real.log s = 4 * Real.log w := by
      rw [hw4, Real.log_pow]; push_cast; ring
    have hl := Real.log_le_sub_one_of_pos hwpos
    have hw1 : 1 ≤ w := by
      by_contra h; push Not at h
      have : w ^ 4 ≤ 1 := pow_le_one₀ hwpos.le h.le
      linarith
    have key : 4 * w ^ 8 ≤ (w + 1) * (w ^ 2 + 1) * (5 * w ^ 4 - 4) := by
      have h18 : w ^ 4 ≤ 18 := by linarith
      exact OMA.keypoly w hw1 h18
    have h2 : s ^ 2 * (2 * Real.log s) - s ^ 2 + 1 ≤ 9 * (s - 1) ^ 2 := by
      rw [hlogs, hw4]
      have e1 : (w ^ 4) ^ 2 * (2 * (4 * Real.log w)) ≤ (w ^ 4) ^ 2 * (8 * (w - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      have e2 : (w ^ 4) ^ 2 * (8 * (w - 1)) ≤ 9 * (w ^ 4 - 1) ^ 2 + (w ^ 4) ^ 2 - 1 := by
        have : (w ^ 4) ^ 2 * (8 * (w - 1)) = 2 * (w - 1) * (4 * w ^ 8) := by ring
        have h3 : 9 * (w ^ 4 - 1) ^ 2 + (w ^ 4) ^ 2 - 1
            = 2 * (w - 1) * ((w + 1) * (w ^ 2 + 1) * (5 * w ^ 4 - 4)) := by ring
        rw [this, h3]
        exact mul_le_mul_of_nonneg_left key (by linarith)
      linarith
    nlinarith [sq_nonneg (s - 1)]
  · have hlt : Real.log t ≤ 8 * M ^ 2 := by
      rw [Real.log_le_iff_le_exp htpos]; exact hte
    rw [hlogt] at hlt
    have e1 : s ^ 2 * (2 * Real.log s) ≤ s ^ 2 * (8 * M ^ 2) :=
      mul_le_mul_of_nonneg_left hlt (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs18.le (by positivity : (0:ℝ) ≤ (M ^ 2 + 1) * s)]
