import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R3.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R3.H2.R2
-- Credit: @GuangyongFu
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R2.H2 := by
  intro n hn
  refine ⟨hn.2, ?_⟩
  have h_sum := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne']
  exact h_sum.2

