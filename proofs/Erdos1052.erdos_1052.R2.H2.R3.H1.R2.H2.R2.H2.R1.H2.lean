import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1.H2
  intro n hn
  exact Nat.factorization_prod_pow_eq_self hn.ne'
