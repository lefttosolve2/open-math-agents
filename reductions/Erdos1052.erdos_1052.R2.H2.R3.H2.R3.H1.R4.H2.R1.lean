import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4
import Mathlib

/-!
# Core 2-adic valuation invariance, head-successor disjointness, and supplier-divisor gap

In any balanced completion (2^a * c, S) with Odd c and 5 <= a, the factor 1 + 2^a is odd,
so u.factorization 2 depends only on the odd core c. Every prime in S \ Heads contributes at
least 1 to the 2-adic sum, strengthening the budget to 4 * Heads.card + S.card + u.factorization 2
<= a + 1. Moreover, Heads is disjoint from its successor image, excludes 3 and 31, and any
head dividing 1 + p for a high-jump prime p satisfies 96 * q <= 1 + p.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4_H2_R1

open Finset
open scoped BigOperators

/-- Core-only 2-adic valuation of u, sharpened head-size budget, head-successor disjointness,
and supplier-divisor gap for high-jump chain heads. -/
def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let Heads := S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
      ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    u.factorization 2 = (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2 ∧
    4 * Heads.card + S.card + u.factorization 2 ≤ a + 1 ∧
    Disjoint Heads (Heads.image (fun q => ordCompl[2] (1 + q))) ∧
    (∀ q ∈ Heads, q ≠ 3 ∧ q ≠ 31 ∧
      (q ∣ u ∨ ∃ p ∈ S, q ∣ 1 + p ∧ (32 ∣ 1 + p → 96 * q ≤ 1 + p)))

/-- Uniform chain-head count bound enriched with core-only 2-adic valuation, sharpened head
budget, head-successor disjointness, and supplier-divisor gap. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let Heads := S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * Heads.card + u.factorization 2 ≤ a + 1 →
      u.factorization 2 = (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 2 →
      4 * Heads.card + S.card + u.factorization 2 ≤ a + 1 →
      Disjoint Heads (Heads.image (fun q => ordCompl[2] (1 + q))) →
      (∀ q ∈ Heads, q ≠ 3 ∧ q ≠ 31 ∧
        (q ∣ u ∨ ∃ p ∈ S, q ∣ 1 + p ∧ (32 ∣ 1 + p → 96 * q ≤ 1 + p))) →
      Heads.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, ?_⟩
  intro a S b u Heads ha hcard hsub hS hbal hcons hbud
  obtain ⟨hu2, hbud2, hdisj, hdiv⟩ := h1 c a S hc ha hsub hS hbal
  exact hK a S ha hcard hsub hS hbal hcons hbud hu2 hbud2 hdisj hdiv

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4_H2_R1
