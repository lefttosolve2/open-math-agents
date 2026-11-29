import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2.R2
-- Credit: @diesimones
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R2.H1 := by
  intro n hn
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.prod_congr rfl (fun p _ => Nat.add_comm _ _)

