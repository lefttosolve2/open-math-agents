import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R2.H3.R1
-- Credit: @diesimones
-- H1 := ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R1.H1 := by
  intro p n j hp _ hle
  have := Nat.mod_le n (p ^ j)
  exact Nat.le_log_of_pow_le hp.one_lt (by omega)

