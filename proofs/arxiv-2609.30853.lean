import OMAStatements.S_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e hnonneg hinitial hrec n
  have hinitial' : e 0 ≤ (1 / 8 : ℝ) := le_trans hinitial (by norm_num)
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1 / 2 : ℝ)^n ≤ 1 := pow_le_one₀ hhalf (by norm_num)
    have hbound : e n ≤ (1 / 8 : ℝ) := calc
      e n ≤ (1 / 2 : ℝ)^n * e 0 := ih
      _ ≤ 1 * e 0 := mul_le_mul_of_nonneg_right hpow (hnonneg 0)
      _ = e 0 := one_mul _
      _ ≤ 1 / 8 := hinitial'
    calc
      e (n + 1) ≤ 4 * (e n)^2 := hrec n
      _ ≤ (1 / 2 : ℝ) * e n := by
        nlinarith [mul_nonneg (hnonneg n) (sub_nonneg.mpr hbound)]
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ)^n * e 0) :=
        mul_le_mul_of_nonneg_left ih hhalf
      _ = (1 / 2 : ℝ)^(n + 1) * e 0 := by rw [pow_succ]; ring
