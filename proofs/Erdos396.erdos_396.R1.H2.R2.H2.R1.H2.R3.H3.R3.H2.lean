import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R3
-- Credit: @nickolasnielsen23
-- H2 := ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3.H2 := by
  intro n p hp hn j hj
  apply Nat.div_eq_of_lt
  have h1 : 2 * n < p ^ (Nat.log p (2 * n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hp.pos hj)

