import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2
-- Credit: @John-A-McMahon
-- H1 (exact seed valuation, proved): the seed 2^a+1 is the factor of u coming from the prime 2.
--   A support prime s dividing the seed occurs exactly once on the right side 2b times prod S,
--   so s^2 does not divide u and s does not divide 1+q for any q in S.
-- H2 (large support, with exact seed valuations): the pair bound, where every seed prime of S
--   is additionally known to satisfy the two conclusions of H1.
-- Glue: apply H1 to every seed prime of S and feed the result into H2.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    1 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ s ∈ S, s ∣ 2^a+1 → ¬ s^2 ∣ u ∧ ∀ q ∈ S, ¬ s ∣ 1+q

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → K < S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (∀ s ∈ S, s ∣ 2^a+1 → ¬ s^2 ∣ u ∧ ∀ q ∈ S, ¬ s ∣ 1+q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, B, hB⟩ := h2 c hc hpow
  refine ⟨K, B, ?_⟩
  intro a S b u ha hcard hK hsub hS heq
  exact hB a S ha hcard hK hsub hS heq (h1 c hc a S (by omega) hS heq)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R1
