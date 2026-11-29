import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter fun q => q+1 ∈ (Finset.range (q+2)).image (fun a => (2 : ℕ)^a)).card ≤ N

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p < q → p < r → p ∣ q+1 → p ∣ r+1 → q = r) ∧
          (S.filter fun q => ∀ p ∈ S, p < q → ¬ p ∣ q+1).card ≤ (S.filter fun q => q+1 ∈ (Finset.range (q+2)).image (fun a => (2 : ℕ)^a)).card + c

def H3 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p < q → p < r → p ∣ q+1 → p ∣ r+1 → q = r) →
    ∃ C : Finset (Finset ℕ), C.card ≤ (S.filter fun q => ∀ p ∈ S, p < q → ¬ p ∣ q+1).card ∧ S ⊆ C.biUnion id ∧
          ∀ T ∈ C, T ⊆ S ∧ (∀ p ∈ T, ∀ q ∈ T, p < q → (∀ r ∈ T, ¬(p < r ∧ r < q)) → p ∣ q+1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2.H1 := by
  intro mersenne factors paths c oc hc
  obtain ⟨N, bound⟩ := mersenne c oc hc
  refine ⟨N+c, ?_⟩
  intro k ok hk b u S hs hi hp he
  have hm := bound k ok hk S hs hi hp he
  obtain ⟨hu, hl⟩ := factors c oc hc k ok hk S hs hi hp he
  obtain ⟨C, hC, hS, ht⟩ := paths S hu
  exact ⟨C, hC.trans (hl.trans (Nat.add_le_add_right hm c)), hS, ht⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R1_H2_R1_H1_R2_H1_R1
