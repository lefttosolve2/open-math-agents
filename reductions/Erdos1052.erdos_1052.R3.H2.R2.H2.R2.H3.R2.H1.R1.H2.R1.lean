import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1

/-! Small prime divisors of the successor of the exact power of two in a unitary perfect number. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1_H2_R1

/-- A fixed finite set of small primes supplies a divisor of the odd
successor whose square covers the full power of two. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    ∃ d : ℕ, d ∣ 2 ^ a + 1 ∧ (∀ p ∈ d.primeFactors, p ≤ K) ∧ 2 ^ a ≤ d ^ 2

/-- For a fixed prime cutoff the small-prime part of the successor grows
at most polynomially in the exponent, by lifting the exponent at each
odd prime. Its square is therefore eventually below the power of two. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ A : ℕ, ∀ a : ℕ, A < a → ∀ d : ℕ, d ∣ 2 ^ a + 1 →
    (∀ p ∈ d.primeFactors, p ≤ K) → d ^ 2 < 2 ^ a

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1.H2 := by
  rintro ⟨K, hK⟩ hsmall
  obtain ⟨A, hA⟩ := hsmall K
  refine ⟨A, fun n hn => ?_⟩
  obtain ⟨d, hd, hp, hsize⟩ := hK n hn
  by_contra! h
  exact (hA _ h d hd hp).not_ge hsize

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1_H2_R1
