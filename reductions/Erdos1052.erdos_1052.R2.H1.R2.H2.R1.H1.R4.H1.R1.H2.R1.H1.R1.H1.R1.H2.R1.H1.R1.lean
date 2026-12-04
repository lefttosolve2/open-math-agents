import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- A nonempty fiber of the power map on the multiplicative group modulo p
-- has size equal to the size of its kernel.
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e →
    ∀ S : Finset ℕ, (∀ q ∈ S, p ∣ 1 + q ^ e) →
      (S.image (fun q => q % p)).card ≤ Nat.gcd e (p - 1)

-- When many primes of the same exponent contribute to p, bound the
-- common divisor of that exponent and the order of the ambient group.
def H2 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      ∀ e : ℕ, K < e →
        B < (n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ e ∧
          n.factorization q = e)).card → Nat.gcd e (p - 1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro hroots ⟨K, B, hbound⟩
  refine ⟨K, B, ?_⟩
  intro n hn hfour p hp hodd hmod hlarge e he
  let S := n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ e ∧
    n.factorization q = e)
  change (S.image (fun q => q % p)).card ≤ B
  by_cases hs : S.card ≤ B
  · exact Finset.card_image_le.trans hs
  · have hdiv : ∀ q ∈ S, p ∣ 1 + q ^ e := by
      intro q hq
      exact (Finset.mem_filter.mp hq).2.2.1
    exact (hroots p e hp (by omega) S hdiv).trans
      (hbound n hn hfour p hp hodd hmod hlarge e he (lt_of_not_ge hs))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
