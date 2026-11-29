import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R1

/-- Each odd prime-power component contributes an even factor to the
unitary divisor sum. The sum equals twice the number. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ n.factorization 2 + 2

/-- The exponents of two in unitary perfect numbers with at least five
distinct prime factors are uniformly bounded. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card → n.factorization 2 ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R7_H2_R1.H2 := by
  intro hcount htwo
  obtain ⟨b, hb⟩ := htwo
  refine ⟨b + 2, ?_⟩
  intro n hn hcard
  exact (hcount n hn).trans (Nat.add_le_add_right (hb n hn hcard) 2)

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R1
