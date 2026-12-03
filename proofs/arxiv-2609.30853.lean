import OMAStatements.S_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e hnn h0 hrec
  have he0 : e 0 ≤ 1 / 8 := by
    refine h0.trans ?_
    norm_num
  have key : ∀ n, e n ≤ (1 / 2 : ℝ) ^ n * e 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hle : e n ≤ e 0 := by
        calc e n ≤ (1 / 2 : ℝ) ^ n * e 0 := ih
          _ ≤ 1 * e 0 := by
            apply mul_le_mul_of_nonneg_right _ (hnn 0)
            exact pow_le_one₀ (by norm_num) (by norm_num)
          _ = e 0 := one_mul _
      have h4 : 4 * e n ≤ 1 / 2 := by linarith
      calc e (n + 1) ≤ 4 * e n ^ 2 := hrec n
        _ = (4 * e n) * e n := by ring
        _ ≤ (1 / 2) * e n := mul_le_mul_of_nonneg_right h4 (hnn n)
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * e 0) := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) * e 0 := by ring
  exact key
