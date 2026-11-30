import Mathlib

open scoped BigOperators

/-!
# Exact formulas for the prime mass system and its model

Source: https://arxiv.org/abs/2611.32537, Lemma 2.1,
Elham Mehdi-Nezhad and Amir M. Rahimi.

These are the integral identities of Lemma 2.1. Prime counting uses the
natural floor of the real argument. The logarithmic integral is normalized
to vanish at 2, as in the paper.
-/

namespace OMA.S_arxiv_2611_32537

noncomputable def primeMass (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t

noncomputable def logarithmicIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

noncomputable def modelMass (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, logarithmicIntegral t / t

theorem main : ∀ x : ℝ, 2 ≤ x →
    primeMass x = (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (x / p)) ∧
    primeMass x = (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x - Chebyshev.theta x ∧
    modelMass x = logarithmicIntegral x * Real.log x - x + 2 := by
  sorry

end OMA.S_arxiv_2611_32537