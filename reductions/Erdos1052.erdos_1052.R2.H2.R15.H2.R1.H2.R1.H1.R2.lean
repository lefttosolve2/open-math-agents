import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∃ C : Finset (Finset ℕ), C.card ≤ N ∧ S ⊆ C.biUnion id ∧
          ∀ T ∈ C, T ⊆ S ∧ (∀ p ∈ T, ∀ q ∈ T, p < q → (∀ r ∈ T, ¬(p < r ∧ r < q)) → p ∣ q+1)

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ T ⊆ S, (∀ p ∈ T, ∀ q ∈ T, p < q → (∀ r ∈ T, ¬(p < r ∧ r < q)) → p ∣ q+1) → T.card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1.H1 := by
  intro cover length c oc hc
  obtain ⟨A, hA⟩ := cover c oc hc
  obtain ⟨B, hB⟩ := length c oc hc
  refine ⟨A*B, ?_⟩
  intro k ok hk b u S hs hi hp he
  obtain ⟨C, hC, hsub, hchains⟩ := hA k ok hk S hs hi hp he
  calc
    S.card ≤ (C.biUnion id).card := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ C, T.card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ C, B := Finset.sum_le_sum fun T hT =>
      hB k ok hk S hs hi hp he T (hchains T hT).1 (hchains T hT).2
    _ = C.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B hC

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2
