import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1

-- Every odd component outside the sum consumes at least one additional factor of two.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime →
    (n.primeFactors.filter fun q => ¬ p ∣ q ^ n.factorization q + 1).card +
      (∑ q ∈ n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1),
        (q ^ n.factorization q + 1).factorization 2) ≤
      (2 * n).factorization 2 + 1

-- Uniformly bound the excess over the two-adic contribution of the p-divisible terms.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p < 128 →
    ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → p ^ 2 ∣ n →
      (2 * n).factorization 2 ≤
        (∑ q ∈ n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1),
        (q ^ n.factorization q + 1).factorization 2) + C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro count excess p hp hodd hsmall
  obtain ⟨C, hC⟩ := excess p hp hodd hsmall
  refine ⟨C + 1, ?_⟩
  intro n hn hd
  have hcount := count n p hn hp
  have hbound := hC n hn hd
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1
