import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R3.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3.H1 := by
  intro n B hn h
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        rw [← Nat.support_factorization]
        exact (Nat.factorization_prod_pow_eq_self hn.ne').symm
    _ ≤ ∏ _p ∈ n.primeFactors, B := Finset.prod_le_prod' h
    _ = B ^ n.primeFactors.card := Finset.prod_const B

