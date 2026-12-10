import OMAStatements.S_arxiv_1907_05253

open OMA.S_arxiv_1907_05253

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_05253.main := by
  intro n hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · constructor
    · rintro ⟨a, ha, hb, hc⟩
      by_contra h
      have hn10 : 10 ≤ n := by omega
      have h10 : (10 : ℝ) ≤ n := by exact_mod_cast hn10
      have h1 : 0 ≤ (a - (n : ℝ) + 2) * (a + (n : ℝ) - 6) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ ((n : ℝ) - 10) * ((n : ℝ) - 2) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · intro h
      refine ⟨(n : ℝ) - 2 + 1 / 10, ?_, ?_, ?_⟩ <;> interval_cases n <;> norm_num
  · constructor
    · rintro ⟨a, ha, hb, hc⟩
      by_contra h
      have hp : 0 < (n : ℝ) - 1 := by linarith
      have hc' := (lt_div_iff₀ hp).mp hc
      by_cases hn2 : n = 2
      · subst n
        norm_num at ha hb hc
        have h1 : 0 ≤ a * (4 - 3 * a) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      · have hn5 : 5 ≤ n := by omega
        have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn5
        have hleft : 1 ≤ (a - 2) ^ 2 := by
          have hh : 0 ≤ (a - 3) * (a - 1) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        have hprod : (1 : ℝ) ≤ (a - 2) ^ 2 / 4 * ((n : ℝ) - 1) := by
          have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 4 ≤ (a - 2) ^ 2 / 4 by linarith) hp.le
          linarith
        have hright : ((n : ℝ) - 1 - a) ^ 2 ≤ 1 := by
          have hh : 0 ≤ (a - (n : ℝ) + 2) * ((n : ℝ) - a) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
        linarith
    · rintro (rfl | rfl)
      · refine ⟨11 / 10, ?_, ?_, ?_⟩ <;> norm_num
      · refine ⟨21 / 10, ?_, ?_, ?_⟩ <;> norm_num
