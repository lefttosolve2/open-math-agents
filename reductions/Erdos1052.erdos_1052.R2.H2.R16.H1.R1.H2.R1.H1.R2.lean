import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R2
open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
          2 ^ (S.filter (fun p => (¬ ∃ q ∈ S, q < p ∧ q ∣ p+1) ∧ ¬ (∃ k : ℕ, p+1 = 2^k))).card ≤ c

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
          (S.filter (fun p => ∃ k : ℕ, p+1 = 2^k)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1.H1 := by
  classical
  intro hodd hm c hc hf he
  obtain ⟨K, hk⟩ := hm c hc hf he
  refine ⟨c + K, ?_⟩
  intro a ha
  dsimp only
  intro S hs hsub hp hbal
  let A := S.filter (fun p => (¬ ∃ q ∈ S, q < p ∧ q ∣ p+1) ∧ ¬ (∃ k : ℕ, p+1 = 2^k))
  let B := S.filter (fun p => ∃ k : ℕ, p+1 = 2^k)
  have hA : 2 ^ A.card ≤ c := hodd c hc hf he a ha S hs hsub hp hbal
  have hB : B.card ≤ K := hk a ha S hs hsub hp hbal
  have hcover : S.filter (fun p => ¬ ∃ q ∈ S, q < p ∧ q ∣ p+1) ⊆ A ∪ B := by
    intro p h
    obtain ⟨hs, hr⟩ := Finset.mem_filter.mp h
    by_cases hm : ∃ k : ℕ, p+1 = 2^k
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hm⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hr, hm⟩)
  have hsmall : A.card ≤ c := ((Nat.lt_two_pow_self (n := A.card)).le).trans hA
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hsmall hB))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R2
