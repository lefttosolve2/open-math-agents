import OMAReductions.R_Erdos87_erdos_87_parts_i_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R2.H1 := by
  intro hcore ε hε hε1
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hcore j] with k hk V _ G hG
  have h := hk V G hG
  set R := SimpleGraph.diagonalRamsey k
  set RG := SimpleGraph.diagonalGraphRamsey G
  have hR : ((j : ℝ) + 1) ^ k * R < ((j : ℝ) + 2) ^ k * RG := by exact_mod_cast h
  have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hq : 1 - ε ≤ ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
    have e : ((j : ℝ) + 1) / ((j : ℝ) + 2) = 1 - 1 / ((j : ℝ) + 2) := by
      field_simp
      ring
    rw [e]
    have : 1 / ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hpow : (1 - ε) ^ k ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k :=
    pow_le_pow_left₀ (by linarith) hq k
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hpk : (0 : ℝ) < ((j : ℝ) + 2) ^ k := by positivity
  have e2 : (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k * R = ((j : ℝ) + 1) ^ k * R / ((j : ℝ) + 2) ^ k := by
    rw [div_pow]
    ring
  have h3 : ((j : ℝ) + 1) ^ k * R / ((j : ℝ) + 2) ^ k < RG := by
    rw [div_lt_iff₀ hpk]
    linarith
  show (1 - ε) ^ k * (R : ℝ) < RG
  calc (1 - ε) ^ k * (R : ℝ) ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ k * R :=
        mul_le_mul_of_nonneg_right hpow hR0
    _ = ((j : ℝ) + 1) ^ k * R / ((j : ℝ) + 2) ^ k := e2
    _ < RG := h3
