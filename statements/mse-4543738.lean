import Mathlib

/-!
# If the partial sums of d(xₖ, xₖ₊₁) are bounded, then (xₙ) is Cauchy

The question: `(xₙ)` is a sequence in a metric space `(X, d)`; prove that if `cₙ = d(x₁, x₂) + d(x₂, x₃) + ⋯ + d(xₙ, xₙ₊₁)` is bounded, then `(xₙ)` is Cauchy. Sequences are indexed from `0`. The partial sums are non-negative and bounded, so `Σ d(xₖ, xₖ₊₁)` converges, and for `m < n`, `d(xₘ, xₙ) ≤ Σ_{k=m}^{n−1} d(xₖ, xₖ₊₁)`, a tail of a convergent series.

Source: https://math.stackexchange.com/questions/4543738
-/

namespace OMA.S_mse_4543738

theorem main : ∀ (X : Type) [MetricSpace X] (x : ℕ → X), (∃ C : ℝ, ∀ n : ℕ, ∑ i ∈ Finset.range n, dist (x i) (x (i + 1)) ≤ C) → CauchySeq x := by
  sorry

end OMA.S_mse_4543738
