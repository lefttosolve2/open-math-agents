import Mathlib

/-!
# Smallest Euclidean dimension for `δ/2`-snowflake embeddings of `n` real points

Source: https://mathoverflow.net/questions/361587

Given `n ≥ 1` real numbers `x₁, ..., xₙ ∈ ℝ` and an exponent `0 < δ < 1`, the question asks
whether there exist points `ξ₁, ..., ξₙ ∈ ℝ^s` satisfying `|xᵢ - xⱼ|^δ = ‖ξᵢ - ξⱼ‖²` for all
`i, j`, and what is the smallest dimension `s` that guarantees the existence of such points for
every choice of `x₁, ..., xₙ ∈ ℝ`.

The answer is `s = n - 1`: by Schoenberg's theorem on negative-type metrics, every `n` points
on the line with the snowflaked metric `|xᵢ - xⱼ|^(δ/2)` embed isometrically into `ℝ^(n-1)`,
while any `n` distinct points (for example `0, 1, ..., n - 1`) have a strictly positive definite
`(n - 1) × (n - 1)` Gram matrix and therefore cannot embed into `ℝ^s` for any `s < n - 1`.

Conventions:
* Points in `ℝ^s` are represented as functions `Fin s → ℝ`, with squared Euclidean distance
  `∑ k : Fin s, (ξ i k - ξ j k) ^ 2`.
* `IsLeast {s : ℕ | Embeddable n δ s} (n - 1)` states both that `s = n - 1` works for every
  `n`-tuple `x : Fin n → ℝ`, and that every `s` with this property satisfies `n - 1 ≤ s`.
-/

namespace OMA.S_mo_361587

/-- `Embeddable n δ s` holds if every `n`-tuple of real numbers `x : Fin n → ℝ` admits
points `ξ : Fin n → Fin s → ℝ` in `ℝ^s` whose squared Euclidean distances equal `|x i - x j|^δ`. -/
def Embeddable (n : ℕ) (δ : ℝ) (s : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, ∃ ξ : Fin n → Fin s → ℝ,
    ∀ i j : Fin n, |x i - x j| ^ δ = ∑ k : Fin s, (ξ i k - ξ j k) ^ 2

/-- For every `n ≥ 1` and `0 < δ < 1`, the smallest dimension `s` such that every `n` real numbers
admit `ξ₁, ..., ξₙ ∈ ℝ^s` with `|xᵢ - xⱼ|^δ = ‖ξᵢ - ξⱼ‖²` is `s = n - 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ < 1 →
      IsLeast {s : ℕ | Embeddable n δ s} (n - 1) := by
  sorry

end OMA.S_mo_361587
