import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2

/-! Bound the exponent using a large prime divisor of the shifted prime power. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- A primitive divisor of p^(2*a)-1 has order 2*a and divides p^a+1.
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p ≠ 2 → 3 < a →
    ∃ q : ℕ, q.Prime ∧ q ∣ p ^ a + 1 ∧ a ≤ q

-- Odd primes in the shifted component also occur in the perfect number.
def H2 : Prop :=
  ∀ n p q : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ^ 2 ∣ n →
    q.Prime → q ≠ 2 → q ∣ p ^ n.factorization p + 1 → q ∣ n

-- Bound the common prime divisors of n and the shifted p-component.
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p < 128 →
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → p ^ 2 ∣ n →
      ∀ q : ℕ, q.Prime → q ∣ n → q ∣ p ^ n.factorization p + 1 → q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro large closure common p hp hodd hsmall
  obtain ⟨B, bound⟩ := common p hp hodd hsmall
  refine ⟨max 3 B, ?_⟩
  intro n hn hd
  by_cases ha : n.factorization p ≤ 3
  · exact ha.trans (le_max_left _ _)
  obtain ⟨q, hq, hshift, haq⟩ := large p (n.factorization p) hp hodd (by omega)
  have hqn := closure n p q hn hp hd hq (by omega) hshift
  exact haq.trans ((bound n hn hd q hq hqn hshift).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2_H2_R1
