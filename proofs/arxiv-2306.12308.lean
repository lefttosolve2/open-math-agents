import OMAStatements.S_arxiv_2306_12308

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht0 ht_le
  by_cases ht_zero : t = 0
  · subst ht_zero
    simp only [Real.log_zero, mul_zero, sub_zero, zero_add, Real.sqrt_zero, zero_sub, neg_sq,
      one_pow, mul_one]
    nlinarith
  · set u := Real.sqrt t with hu_def
    have hu_sq : u ^ 2 = t := Real.sq_sqrt ht0
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr ht_pos
    have hlog : Real.log t = 2 * Real.log u := by
      rw [← hu_sq, Real.log_pow]
      norm_num
    have hlhs : t * Real.log t - t + 1 = 2 * u ^ 2 * Real.log u - u ^ 2 + 1 := by
      rw [hlog, hu_sq]
      ring
    rw [hlhs]
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    by_cases hu4 : u ≤ 4
    · have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
      have h2 : 2 * u ^ 2 * Real.log u - u ^ 2 + 1 ≤ (2 * u + 1) * (u - 1) ^ 2 := by
        nlinarith [sq_nonneg u]
      have h3 : (2 * u + 1) * (u - 1) ^ 2 ≤ 9 * M ^ 2 * (u - 1) ^ 2 := by
        nlinarith [sq_nonneg (u - 1)]
      linarith
    · push Not at hu4
      by_cases hu20 : u ≤ 20
      · have hexp3 : (20 : ℝ) < Real.exp 3 := by
          have he : (2.718281828 : ℝ) < Real.exp 1 := by
            have := Real.exp_one_gt_d9
            linarith
          have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [h3]
          nlinarith [sq_nonneg (Real.exp 1)]
        have hlu : Real.log u ≤ 3 := by
          rw [Real.log_le_iff_le_exp hu_pos]
          linarith
        nlinarith [sq_nonneg u, sq_nonneg (u - 1)]
      · push Not at hu20
        have hlt_log : Real.log t ≤ 8 * M ^ 2 := (Real.log_le_iff_le_exp ht_pos).mpr ht_le
        have hlu : Real.log u ≤ 4 * M ^ 2 := by linarith
        have h1 : 2 * u ^ 2 * Real.log u - u ^ 2 + 1 ≤ 8 * M ^ 2 * u ^ 2 := by
          nlinarith [sq_nonneg u]
        have h2 : 8 * u ^ 2 ≤ 9 * (u - 1) ^ 2 := by nlinarith
        nlinarith
