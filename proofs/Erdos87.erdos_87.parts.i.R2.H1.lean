import OMAReductions.R_Erdos87_erdos_87_parts_i_R2

open Filter

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R2.H1 := by
  intro h ε hε hε1
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have hj_lt : (1 : ℝ) / ((j : ℝ) + 2) < ε := by
    have h1 : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact lt_of_le_of_lt h1 hj
  have hfrac : 1 - ε ≤ ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
    have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have : ((j : ℝ) + 1) / ((j : ℝ) + 2) = 1 - 1 / ((j : ℝ) + 2) := by
      field_simp [hpos.ne']
      ring
    linarith
  filter_upwards [h j] with k hk V _ G hchi
  have hnat : ((j + 1 : ℕ) : ℝ) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) <
      ((j + 2 : ℕ) : ℝ) ^ k * (SimpleGraph.diagonalGraphRamsey G : ℝ) := by
    exact_mod_cast hk V G hchi
  have hj2_pos : (0 : ℝ) < ((j : ℝ) + 2) ^ k := by positivity
  have hdiv : (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) <
      (SimpleGraph.diagonalGraphRamsey G : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ hj2_pos]
    push_cast at hnat
    linarith
  have hpow_le : (1 - ε) ^ k ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k :=
    pow_le_pow_left₀ (by linarith) hfrac k
  have hR_nn : (0 : ℝ) ≤ (SimpleGraph.diagonalRamsey k : ℝ) := Nat.cast_nonneg _
  have hmul_le : (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) ≤
      (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) :=
    mul_le_mul_of_nonneg_right hpow_le hR_nn
  exact lt_of_le_of_lt hmul_le hdiv
