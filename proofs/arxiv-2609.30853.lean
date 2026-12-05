import OMAStatements.S_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e h0 he0 hrec n
  have hc : (2 : ℝ) ^ (-20 : ℤ) = 1 / 1048576 := by norm_num
  rw [hc] at he0
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : (1 / 2 : ℝ) ^ n * e 0 ≤ e 0 := mul_le_of_le_one_left (h0 0) hpow
    have hen : e n ≤ 1 / 1048576 := le_trans ih (le_trans hle he0)
    have h1 := hrec n
    have h2 := h0 n
    have h3 : e n * e n ≤ e n * (1 / 1048576) := mul_le_mul_of_nonneg_left hen h2
    rw [pow_succ]
    nlinarith [h1, h3, ih]
