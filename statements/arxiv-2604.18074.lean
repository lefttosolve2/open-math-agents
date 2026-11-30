import Mathlib

/-!
# Nonsingular parameters for the genus-four Howe family

Ryo Ohashi, *Generalized Howe curves of genus 4, 5, and 6 with completely decomposable Jacobians*,
Lemma 3.3.
https://arxiv.org/abs/2604.18074

The four nonvanishing constraints (3.2) on the two Legendre parameters
ensure that the parameters recovered by (3.3) avoid zero and both signs of one
and that their squares are distinct.
-/

namespace OMA.S_arxiv_2604_18074

theorem main : ∀ {K : Type*} [Field K] (p : ℕ) [CharP K p] (_hp : 5 < p)
    (a b : K) (_h₁₀ : a ≠ 0) (_h₁₁ : a ≠ 1) (_h₃₀ : b ≠ 0) (_h₃₁ : b ≠ 1)
    (_h₁ : a - b ≠ 0) (_h₂ : a ^ 2 - b ≠ 0)
    (_h₃ : a ^ 2 - 2 * a + b ≠ 0)
    (_h₄ : 2 * a * b - a ^ 2 - b ≠ 0),
    let d := a ^ 2 - 2 * a + b
    let s := (a ^ 2 - b) / d
    let t := (2 * a * b - a ^ 2 - b) / d
    s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 ∧ t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧ s ^ 2 ≠ t ^ 2 := by
  sorry

end OMA.S_arxiv_2604_18074
