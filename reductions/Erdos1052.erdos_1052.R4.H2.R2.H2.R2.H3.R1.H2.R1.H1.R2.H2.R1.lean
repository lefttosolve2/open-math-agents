import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H1_R2_H2_R1

/-- After deleting boundedly many primes, all eligible square divisibilities disappear. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ C : Finset ℕ, C.card ≤ K ∧ ∀ q ∈ n.primeFactors \ C,
      ∀ p ∈ n.primeFactors \ C, p ≠ 2 →
      ∀ d ∈ (n.factorization q).divisors, Odd (n.factorization q / d) →
        2 * d ∣ p - 1 → ¬ p ^ 2 ∣ q ^ d + 1

/-- A transversal of prime divisors bounds a family of pairwise coprime integers. -/
def H2 : Prop :=
  ∀ T C : Finset ℕ, ∀ g : ℕ → ℕ,
    (∀ q ∈ T, ∀ r ∈ T, q ≠ r → Nat.Coprime (g q) (g r)) →
    (∀ q ∈ T, ∃ p ∈ C, Nat.Prime p ∧ p ∣ g q) → T.card ≤ C.card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨K, cover⟩ count
  refine ⟨K, ?_⟩
  intro n hn T hT f hcop edge
  obtain ⟨C, hC, clean⟩ := cover n hn
  apply le_trans (count T C (fun q => q * f q) hcop _) hC
  intro q hq
  obtain ⟨hp, ho, d, hd, hodd, hcong, hsq⟩ := edge q hq
  by_cases h : q ∈ C
  · exact ⟨q, h, Nat.prime_of_mem_primeFactors (hT hq), dvd_mul_right _ _⟩
  by_cases hf : f q ∈ C
  · exact ⟨f q, hf, Nat.prime_of_mem_primeFactors hp, dvd_mul_left _ _⟩
  exact False.elim (clean q (Finset.mem_sdiff.mpr ⟨hT hq, h⟩)
    (f q) (Finset.mem_sdiff.mpr ⟨hp, hf⟩) ho d hd hodd hcong hsq)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H1_R2_H2_R1
