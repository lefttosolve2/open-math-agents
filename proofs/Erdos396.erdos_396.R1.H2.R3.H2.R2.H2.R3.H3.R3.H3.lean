import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R3
-- Credit: @AdrianNO1
-- H3 := ∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3.H3 := by
  intro n p j hp hn h
  have h1 : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have h2 : p ^ j ≤ 2 * n := by omega
  exact Nat.le_log_of_pow_le hp.one_lt h2

