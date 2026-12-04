import OMAStatements.S_arxiv_2306_12308

namespace OMA.P_arxiv_2306_12308

open OMA.S_arxiv_2306_12308

theorem solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht ht_le
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_mul, sub_zero, zero_add, Real.sqrt_zero, zero_sub, neg_sq, one_pow, mul_one]
    linarith
  set u : ℝ := Real.sqrt t
  have hu_pos : 0 < u := Real.sqrt_pos.mpr ht_pos
  have hu2 : u ^ 2 = t := Real.sq_sqrt ht
  have hlog : Real.log t = 2 * Real.log u := by
    rw [← hu2, Real.log_pow]
    norm_num
  rw [hlog, ← hu2]
  by_cases hu4 : u ≤ 4
  · have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hstep1 : u ^ 2 * (2 * Real.log u) - u ^ 2 + 1 ≤
        u ^ 2 * (2 * (u - 1)) - u ^ 2 + 1 := by
      have : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith
    have hfact : u ^ 2 * (2 * (u - 1)) - u ^ 2 + 1 = (2 * u + 1) * (u - 1) ^ 2 := by ring
    rw [hfact] at hstep1
    have hcoeff : 2 * u + 1 ≤ 9 * M ^ 2 := by linarith
    calc u ^ 2 * (2 * Real.log u) - u ^ 2 + 1
        ≤ (2 * u + 1) * (u - 1) ^ 2 := hstep1
      _ ≤ (9 * M ^ 2) * (u - 1) ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  · push Not at hu4
    by_cases hu18 : u ≤ 18
    · have hexp3 : (18 : ℝ) ≤ Real.exp 3 := by
        have he : (2.71 : ℝ) < Real.exp 1 := by
          have := Real.exp_one_gt_d9
          linarith
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [h3]
        nlinarith [sq_nonneg (Real.exp 1)]
      have hlog3 : Real.log u ≤ 3 := by
        rw [Real.log_le_iff_le_exp hu_pos]
        exact hu18.trans hexp3
      have h1 : u ^ 2 * (2 * Real.log u) - u ^ 2 + 1 ≤ 5 * u ^ 2 + 1 := by
        nlinarith [sq_nonneg u]
      have h2 : 5 * u ^ 2 + 1 ≤ 9 * (u - 1) ^ 2 := by nlinarith
      have h3 : 9 * (u - 1) ^ 2 ≤ 9 * M ^ 2 * (u - 1) ^ 2 := by
        nlinarith [sq_nonneg (u - 1)]
      linarith
    · push Not at hu18
      have hlog_bound : Real.log u ≤ 4 * M ^ 2 := by
        have hlogt : Real.log t ≤ 8 * M ^ 2 := by
          rw [Real.log_le_iff_le_exp ht_pos]
          exact ht_le
        rw [hlog] at hlogt
        linarith
      have h1 : u ^ 2 * (2 * Real.log u) - u ^ 2 + 1 ≤ 8 * M ^ 2 * u ^ 2 := by
        have hu1 : 1 ≤ u ^ 2 := by nlinarith
        nlinarith [sq_nonneg u]
      have h2 : 8 * u ^ 2 ≤ 9 * (u - 1) ^ 2 := by nlinarith
      have h3 : 8 * M ^ 2 * u ^ 2 ≤ 9 * M ^ 2 * (u - 1) ^ 2 := by
        have : 0 ≤ M ^ 2 := sq_nonneg M
        nlinarith
      linarith

end OMA.P_arxiv_2306_12308

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main :=
  OMA.P_arxiv_2306_12308.solution
