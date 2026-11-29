import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H3 := ∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3.H3 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3.H3
  intro n p j hp hn h
  have := Nat.mod_le n (p ^ j)
  exact Nat.le_log_of_pow_le hp.one_lt (by omega)
