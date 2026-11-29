import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R3
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3.H1
  intro n p j _
  exact Nat.mul_div_le_mul_div_assoc 2 n (p ^ j)
