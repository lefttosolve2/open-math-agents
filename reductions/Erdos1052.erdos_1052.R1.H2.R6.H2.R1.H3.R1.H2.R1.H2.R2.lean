import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1_H2_R2

/-- In the family with a prescribed odd prime square, bound the prime
divisors of the successor of the exact power of two. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    q ^ 2 ∣ n → ∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B

/-- For a fixed smoothness bound, exponents coprime to their successors
are bounded. For each odd prime divisor, lifting the exponent bounds its
multiplicity in terms of the prime alone. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ a : ℕ, Nat.Coprime a (2 ^ a + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p ≤ B) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1.H2 := by
  intro primes exponents q hq hodd
  obtain ⟨B, hB⟩ := primes q hq hodd
  obtain ⟨A, hA⟩ := exponents B
  refine ⟨A + 2, ?_⟩
  intro n hn hc hs
  exact (OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn).trans
    (Nat.add_le_add_right (hA _ hc (hB n hn hc hs)) 2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1_H2_R1_H2_R2
