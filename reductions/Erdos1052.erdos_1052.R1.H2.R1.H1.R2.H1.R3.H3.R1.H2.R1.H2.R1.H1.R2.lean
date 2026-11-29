import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2

-- Each contributing component supplies a factor of p to the unitary divisor sum.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    (n.primeFactors.filter fun q => p ∣ q ^ n.factorization q + 1).card ≤
      n.factorization p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p < 128 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ^ 2 ∣ n → n.factorization p ≤ A

-- Bound the components whose shifted prime power contributes no factor of p.
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p < 128 →
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → p ^ 2 ∣ n →
      (n.primeFactors.filter fun q => ¬ p ∣ q ^ n.factorization q + 1).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro count val rest p hp hodd hsmall
  obtain ⟨A, hA⟩ := val p hp hodd hsmall
  obtain ⟨B, hB⟩ := rest p hp hodd hsmall
  refine ⟨A + B, ?_⟩
  intro n hn hd
  have h := Nat.add_le_add ((count n p hn hp hodd).trans (hA n hn hd)) (hB n hn hd)
  rwa [Finset.card_filter_add_card_filter_not] at h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2
