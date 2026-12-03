import OMAStatements.S_arxiv_2609_30853

/-!
Proof of `OMA.S_arxiv_2609_30853.main` by induction on `n`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e hnonneg h0 hrec n
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle0 : e n ≤ e 0 := le_trans ih (mul_le_of_le_one_left (hnonneg 0) hp)
    have h18 : e 0 ≤ 1 / 8 := le_trans h0 (by norm_num)
    have he0 : 4 * e n ≤ (1 / 2 : ℝ) := by linarith
    have hmul : 4 * e n * e n ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * e 0) :=
      mul_le_mul he0 ih (hnonneg n) (by norm_num)
    calc
      e (n + 1) ≤ 4 * (e n) ^ 2 := hrec n
      _ = 4 * e n * e n := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * e 0) := hmul
      _ = (1 / 2 : ℝ) ^ (n + 1) * e 0 := by ring
