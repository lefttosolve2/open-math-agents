import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3.R3
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R3.H2
  intro n p hp hn j hj
  apply Nat.div_eq_of_lt
  exact (Nat.lt_pow_of_log_lt hp.one_lt hj)
