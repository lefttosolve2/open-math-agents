import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R3
-- Credit: @0aisi09
-- uses note #405010
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q ≠ 2 →     ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),       (p + 1).factorization q ≤ n.factorization q

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R3.H1 := by
  exact OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R3.h1_holds

