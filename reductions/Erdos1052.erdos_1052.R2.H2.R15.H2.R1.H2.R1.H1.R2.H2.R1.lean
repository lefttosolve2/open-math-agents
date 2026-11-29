import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter fun p => p % 3 ≠ 1).card ≤ N

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ T ⊆ S, (∀ p ∈ T, p % 3 = 1) → (∀ p ∈ T, ∀ q ∈ T, p < q → (∀ r ∈ T, ¬(p < r ∧ r < q)) → p ∣ q+1) → T.card ≤ N

def H3 : Prop :=
  ∀ (T : Finset ℕ) (A B : ℕ),
    (T.filter fun p => p % 3 ≠ 1).card ≤ A →
    (∀ p ∈ T, ∀ q ∈ T, p < q → (∀ r ∈ T, ¬(p < r ∧ r < q)) → p ∣ q+1) →
    (∀ U ⊆ T, (∀ p ∈ U, p % 3 = 1) →
      (∀ p ∈ U, ∀ q ∈ U, p < q → (∀ r ∈ U, ¬(p < r ∧ r < q)) → p ∣ q+1) → U.card ≤ B) →
    T.card ≤ A + (A+1)*B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2.H2 := by
  intro exceptions runs splitChain c oc hc
  obtain ⟨A, hA⟩ := exceptions c oc hc
  obtain ⟨B, hB⟩ := runs c oc hc
  refine ⟨A + (A+1)*B, ?_⟩
  intro k ok hk b u S hs hi hp he T hT hchain
  apply splitChain T A B _ hchain
  · intro U hU hgood hlinks
    exact hB k ok hk S hs hi hp he U (hU.trans hT) hgood hlinks
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ hT)).trans
      (hA k ok hk S hs hi hp he)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2_H2_R1
