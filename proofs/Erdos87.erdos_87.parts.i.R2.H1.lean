import OMAReductions.R_Erdos87_erdos_87_parts_i_R2

-- Step Erdos87.erdos_87.parts.i.R2.H1: bridge from the integer bounds to the real statement.

open Filter

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R2.H1 := by
  intro h ε hε hε1
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  filter_upwards [h j] with k hk V _ G hG
  have hnat := hk V G hG
  have hreal : ((j : ℝ) + 1) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) <
      ((j : ℝ) + 2) ^ k * (SimpleGraph.diagonalGraphRamsey G : ℝ) := by
    exact_mod_cast hnat
  have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hle : 1 - ε ≤ ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
    rw [le_div_iff₀ hj2]
    have h1 : 1 < ε * ((j : ℝ) + 2) := by
      rw [div_lt_iff₀ hε] at hj
      nlinarith
    nlinarith
  have hpow : (1 - ε) ^ k ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k :=
    pow_le_pow_left₀ (by linarith) hle k
  have hR : (0 : ℝ) ≤ (SimpleGraph.diagonalRamsey k : ℝ) := by positivity
  have hpk : (0 : ℝ) < ((j : ℝ) + 2) ^ k := by positivity
  show (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) < (SimpleGraph.diagonalGraphRamsey G : ℝ)
  calc (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ)
      ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) :=
        mul_le_mul_of_nonneg_right hpow hR
    _ = ((j : ℝ) + 1) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) / ((j : ℝ) + 2) ^ k := by
        rw [div_pow]; ring
    _ < (SimpleGraph.diagonalGraphRamsey G : ℝ) := by
        rw [div_lt_iff₀ hpk]; linarith
