import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ n B : ℕ, 0 < n → (∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ B) →     n ≤ B ^ n.primeFactors.card

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R1.H1
  intro n B hn h
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := (Nat.factorization_prod_pow_eq_self hn.ne').symm
    _ ≤ ∏ _p ∈ n.primeFactors, B := Finset.prod_le_prod' h
    _ = B ^ n.primeFactors.card := Finset.prod_const B
