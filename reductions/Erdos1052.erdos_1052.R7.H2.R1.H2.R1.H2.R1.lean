import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R1_H2_R1

/-- Every prime in the unitary sum of the even prime-power component
also divides the unitary perfect number. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ, p.Prime →
    p ∣ 2 ^ (n.factorization 2) + 1 → p ∣ n

/-- Uniform bound on the prime divisors shared with the sum of the
unitary divisors of the even component. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card → ∀ p : ℕ, p.Prime → p ∣ n →
    p ∣ 2 ^ (n.factorization 2) + 1 → p ≤ P

/-- For exponent at least four, a primitive prime divisor of
two to twice the exponent minus one gives this lower bound. -/
def H3 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ a ≤ p

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R1.H2 := by
  intro hdiv hbound hprime
  obtain ⟨P, hP⟩ := hbound
  refine ⟨max 3 P, ?_⟩
  intro n hn hc
  by_cases ha : 4 ≤ n.factorization 2
  · obtain ⟨p, hp, hd, hle⟩ := hprime _ ha
    exact hle.trans ((hP n hn hc p hp (hdiv n hn p hp hd) hd).trans (le_max_right _ _))
  · omega

end OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R1_H2_R1
