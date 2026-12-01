import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1

/-- Each repeated odd prime contributes at least one further factor of two
to the product of the unitary divisor sums of the prime powers. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun q => 2 ≤ n.factorization q).card +
      (∑ q ∈ n.primeFactors.filter (fun q => n.factorization q = 1),
        (q + 1).factorization 2) ≤ n.factorization 2 + 2

/-- The factors contributed by primes of exponent one account for the
two-adic valuation of n up to a uniform additive deficit. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    n.factorization 2 ≤ C +
      ∑ q ∈ n.primeFactors.filter (fun q => n.factorization q = 1),
        (q + 1).factorization 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H2 := by
  intro hcount ⟨C, hdeficit⟩
  refine ⟨C + 2, ?_⟩
  intro n hn hk
  have hc := hcount n hn
  have hd := hdeficit n hn hk
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H2_R1
