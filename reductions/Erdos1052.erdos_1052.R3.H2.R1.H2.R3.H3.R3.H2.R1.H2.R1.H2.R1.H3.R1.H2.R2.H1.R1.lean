import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1

/-- The selected successors each supply a copy of the odd prime in the unitary divisor sum. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors.erase 2,
    p ^ (n.primeFactors.filter fun q => n.factorization q = 1 ∧ p ∣ q + 1).card ∣ n

/-- Uniformly bound the exponents of odd prime powers in this range. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, n.factorization p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H1 := by
  rintro hd ⟨B, hB⟩
  refine ⟨B, ?_⟩
  intro n hn hk p hp
  obtain ⟨hprime, _, hn0⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)
  exact ((hprime.pow_dvd_iff_le_factorization hn0).mp (hd n hn p hp)).trans (hB n hn hk p hp)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1
