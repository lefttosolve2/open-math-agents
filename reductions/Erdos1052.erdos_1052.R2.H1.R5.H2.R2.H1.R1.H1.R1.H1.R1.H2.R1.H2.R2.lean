import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

-- Each odd prime-power component contributes an even factor to the unitary sum.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ n.factorization 2 + 2

-- Uniformly bound the two-adic valuation in the specified mixed-exponent family.
def H2 : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → n.factorization 2 ≤ a

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro hcount ⟨a, ha⟩
  refine ⟨a + 2, ?_⟩
  intro n hn hf hr
  exact (hcount n hn).trans (Nat.add_le_add_right (ha n hn hf hr) 2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
