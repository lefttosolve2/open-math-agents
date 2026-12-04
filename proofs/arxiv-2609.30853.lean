import OMAStatements.S_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e he0 hinit hrec n
  have h4e0 : 4 * e 0 ≤ (1 / 2 : ℝ) := by
    have hpow : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 8 := by norm_num
    have hle : e 0 ≤ 1 / 8 := hinit.trans hpow
    linarith
  induction n with
  | zero => simp
  | succ k ih =>
    have hhalf_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hek_le : e k ≤ e 0 := by
      calc
        e k ≤ (1 / 2 : ℝ) ^ k * e 0 := ih
        _ ≤ 1 * e 0 := mul_le_mul_of_nonneg_right hhalf_le (he0 0)
        _ = e 0 := one_mul _
    calc
      e (k + 1) ≤ 4 * (e k) ^ 2 := hrec k
      _ = (4 * e k) * e k := by ring
      _ ≤ (4 * e 0) * ((1 / 2 : ℝ) ^ k * e 0) :=
            mul_le_mul (by linarith) ih (he0 k) (by linarith [he0 0])
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * e 0) :=
            mul_le_mul_of_nonneg_right h4e0 (mul_nonneg (by positivity) (he0 0))
      _ = (1 / 2 : ℝ) ^ (k + 1) * e 0 := by rw [pow_succ']; ring
