import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1
-- Credit: @zangetsu787
-- Splits the uniform pair bound H1 by the parity of the exponent a.  The two cases have genuinely
-- different structure: for even a every prime divisor of 2^a+1 is 1 mod 4 (order/Fermat factor
-- argument), while odd a is not covered by that argument.  H1 is the even-exponent bound, H2 the
-- odd-exponent bound.  main recombines them with B = max B_even B_odd by `by_cases 2 ∣ a`.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      2 ∣ a → min p r ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      ¬ 2 ∣ a → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1 := by
  intro he ho c hc hpow
  obtain ⟨Be, hBe⟩ := he c hc hpow
  obtain ⟨Bo, hBo⟩ := ho c hc hpow
  refine ⟨max Be Bo, ?_⟩
  intro a S b u ha hcard hsub hS heq p r hp hr hpr hpS hrS hne
  by_cases h2a : 2 ∣ a
  · exact le_trans (hBe a S ha hcard hsub hS heq p r hp hr hpr hpS hrS hne h2a)
      (Nat.le_max_left _ _)
  · exact le_trans (hBo a S ha hcard hsub hS heq p r hp hr hpr hpS hrS hne h2a)
      (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1
