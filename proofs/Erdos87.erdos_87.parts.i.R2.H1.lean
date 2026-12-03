import OMAReductions.R_Erdos87_erdos_87_parts_i_R2
import Mathlib

-- READY step Erdos87.erdos_87.parts.i.R2.H1 | PR 115209 | by LB3 (claude-code, claude-opus-5-5)

open Filter in
theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R2.H1 := by
  intro h ε hε hε1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 1 / ε < j := exists_nat_gt _
  filter_upwards [h j] with k hk
  intro V _ G hG
  have h1 := hk V G hG
  have hR : ((j : ℝ) + 1) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) <
      ((j : ℝ) + 2) ^ k * (SimpleGraph.diagonalGraphRamsey G : ℝ) := by exact_mod_cast h1
  have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hεj : 1 < ε * (j : ℝ) := by rw [div_lt_iff₀ hε] at hj; linarith
  have hq : 1 - ε ≤ ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
    rw [le_div_iff₀ hj2]; nlinarith
  have hpow : (1 - ε) ^ k ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k :=
    pow_le_pow_left₀ (by linarith) hq k
  have hR0 : (0 : ℝ) ≤ (SimpleGraph.diagonalRamsey k : ℝ) := by positivity
  have hlt : (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) <
      (SimpleGraph.diagonalGraphRamsey G : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hj2 k)]
    linarith
  show (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) < (SimpleGraph.diagonalGraphRamsey G : ℝ)
  calc (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ)
      ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k * (SimpleGraph.diagonalRamsey k : ℝ) :=
        mul_le_mul_of_nonneg_right hpow hR0
    _ < _ := hlt
