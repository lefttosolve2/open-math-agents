import Mathlib

/-!
# MathOverflow 84999: Error exponent in hypothesis testing

Source: https://mathoverflow.net/questions/84999
Credit: @YevhenDiachenko0

The post asks what is wrong with a reasoning that, for acceptance regions `Aₙ ⊆ Xⁿ` chosen so
that both error probabilities `αₙ = P₁ⁿ(Aₙᶜ)` and `βₙ = P₂ⁿ(Aₙ)` tend to `0`, uses the displayed
limits (1) `-(1/n) log αₙ → D(P₂‖P₁)` and (2) `-(1/n) log βₙ → D(P₁‖P₂)` for the same regions
(and concludes that the Bayesian exponent is `min(D(P₁‖P₂), D(P₂‖P₁))`). We state the weakest
form of that premise: for every pair of distinct distributions with full support on a finite set
`X = Fin k` there is SOME sequence of acceptance regions with `αₙ, βₙ → 0` satisfying both (1)
and (2). (Full support keeps both divergences finite; natural logarithms on both sides, the base
does not matter.) Conventions: `D(P‖Q) = ∑ₓ P(x) log (P(x)/Q(x))`; Mathlib's `Real.log 0 = 0`.
-/

open Filter Topology

namespace OMA.S_mo_84999

/-- The product probability `Pⁿ(x) = ∏ᵢ P(xᵢ)` of a word `x ∈ Xⁿ`, `X = Fin k`. -/
noncomputable def prodProb {k n : ℕ} (P : Fin k → ℝ) (x : Fin n → Fin k) : ℝ := ∏ i, P (x i)

/-- Kullback-Leibler divergence `D(P‖Q) = ∑ₓ P(x) log (P(x)/Q(x))`. -/
noncomputable def KL {k : ℕ} (P Q : Fin k → ℝ) : ℝ := ∑ x, P x * Real.log (P x / Q x)

/-- Type I error `αₙ = P₁ⁿ(Aₙᶜ)`. -/
noncomputable def alpha {k : ℕ} (P₁ : Fin k → ℝ) (A : ∀ n : ℕ, Finset (Fin n → Fin k))
    (n : ℕ) : ℝ :=
  ∑ x ∈ (A n)ᶜ, prodProb P₁ x

/-- Type II error `βₙ = P₂ⁿ(Aₙ)`. -/
noncomputable def beta {k : ℕ} (P₂ : Fin k → ℝ) (A : ∀ n : ℕ, Finset (Fin n → Fin k))
    (n : ℕ) : ℝ :=
  ∑ x ∈ A n, prodProb P₂ x

theorem main : ∀ (k : ℕ) (P₁ P₂ : Fin k → ℝ), (∀ x, 0 < P₁ x) → (∀ x, 0 < P₂ x) →
    ∑ x, P₁ x = 1 → ∑ x, P₂ x = 1 → P₁ ≠ P₂ →
    ∃ A : ∀ n : ℕ, Finset (Fin n → Fin k),
      Tendsto (alpha P₁ A) atTop (𝓝 0) ∧ Tendsto (beta P₂ A) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (alpha P₁ A n)) atTop (𝓝 (KL P₂ P₁)) ∧
      Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (beta P₂ A n)) atTop (𝓝 (KL P₁ P₂)) := by
  sorry

end OMA.S_mo_84999
