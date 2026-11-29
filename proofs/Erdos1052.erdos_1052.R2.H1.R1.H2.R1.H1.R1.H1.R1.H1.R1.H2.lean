import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @0aisi09
-- H2 := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)     let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)     let c := ∏ r ∈ R, r ^ n.factorization r     let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)     4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →     ∀ p ∈ T, ∀ q ∈ R, 2 * q ^ n.factorization q ∣ p + 1 →     ¬ 5 ≤ n.factorization 2 → q ≤ B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.two_power_bound

