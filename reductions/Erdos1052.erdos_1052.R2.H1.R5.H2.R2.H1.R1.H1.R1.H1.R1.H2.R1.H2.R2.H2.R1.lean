import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

-- Take the two-adic valuation of the unitary divisor-sum product.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    n.factorization 2 + 1 = (∑ q ∈ S, (q + 1).factorization 2) +
      (∑ q ∈ T, (q ^ n.factorization q + 1).factorization 2)

-- Bound the total contribution from odd primes occurring once.
def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    (∑ q ∈ S, (q + 1).factorization 2) ≤ b

-- Bound the total contribution from the higher odd prime powers.
def H3 : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q ≠ 1)
    (∑ q ∈ T, (q ^ n.factorization q + 1).factorization 2) ≤ c

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  rintro hsum ⟨b, hb⟩ ⟨c, hc⟩
  refine ⟨b + c, ?_⟩
  intro n hn hs hr
  have heq := hsum n hn
  have hle := Nat.add_le_add (hb n hn hs hr) (hc n hn hs hr)
  dsimp only at heq hle
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
