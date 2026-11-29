import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R3
-- Credit: @diesimones
-- H1 := ∀ p n j : ℕ, 1 < p → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3.H1 := by
  intro p n j hp hle
  have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hpj : 0 < p ^ j := Nat.pow_pos (by omega)
  have hle2 : p ^ j ≤ 2 * n := by omega
  have hn : 2 * n ≠ 0 := by omega
  exact Nat.le_log_of_pow_le hp hle2

