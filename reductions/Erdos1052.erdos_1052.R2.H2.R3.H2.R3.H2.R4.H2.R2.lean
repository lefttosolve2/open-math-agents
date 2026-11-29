import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4
import Mathlib

/-!
# Modulo-3, parity of 2-adic valuation, and modulo-31 jump obstruction

Any high-jump prime chain f 0, ..., f L inside a set S of primes >= 3 satisfying 32 | 1 + f i
and ordCompl[2] (1 + f i) = f (i + 1) obeys f i % 3 = 1, odd 2-adic valuation of 1 + f i, and
f i % 31 != 0 for all i + 2 < L. Moreover, no 30 consecutive steps with i + 32 < L can all have
2-adic valuation 5, forcing at least one step with valuation >= 7 in every block of length 30.
H1 establishes these chain invariants, and H2 isolates the remaining impossibility statement.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R2

open Finset
open scoped BigOperators

/-- Structural invariants of high-jump prime chains modulo 3 and modulo 31. -/
def H1 : Prop :=
  ∀ (u L : ℕ) (S : Finset ℕ) (f : ℕ → ℕ),
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime) →
    (∀ i ≤ L, f i ∈ S) →
    (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
    (∀ i, i + 2 < L → f i % 3 = 1 ∧ Odd ((1 + f i).factorization 2) ∧ f i % 31 ≠ 0) ∧
    (∀ i, i + 32 < L → ∃ j ∈ Finset.Ico i (i + 30), 7 ≤ (1 + f j).factorization 2)

/-- High-jump chain impossibility enriched with modulo-3, odd-valuation, and jump-7 invariants. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i, i + 2 < L → f i % 3 = 1 ∧ Odd ((1 + f i).factorization 2) ∧ f i % 31 ≠ 0) →
      (∀ i, i + 32 < L → ∃ j ∈ Finset.Ico i (i + 30), 7 ≤ (1 + f j).factorization 2) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * L + u.factorization 2 ≤ a + 1 → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨L, hL⟩ := h2 c hc hpow
  refine ⟨L, ?_⟩
  intro a S b u ha hcard hsub hS hbal f hfS hchain hcons hbud
  obtain ⟨hmod, hjump⟩ := h1 u L S f hsub (fun p hp => (hS p hp).1) hfS hchain
  exact hL a S ha hcard hsub hS hbal f hfS hchain hmod hjump hcons hbud

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R2
