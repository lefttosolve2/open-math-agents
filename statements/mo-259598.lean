import Mathlib

/-!
# Karlin–Rubin monotone likelihood ratio: strict cutoff separation fails

Source: https://mathoverflow.net/questions/259598
Credit: @jaredwilder

READING CHOICES:
- The source specifically asks whether a nondecreasing likelihood ratio always admits a threshold separating points strictly below and weakly above a statistic cutoff.
- We state that quoted assertion, rather than the full Karlin–Rubin theorem, which is not the disputed assertion.
- We use arbitrary finite sample spaces with normalized nonnegative probability mass functions; the counterexample is discrete and already refutes a claim quantified over all density or mass functions.
- The first mass function is strictly positive to avoid division by zero. A disproof within this more restrictive class refutes the original universal assertion.
- The statistic cutoff is arbitrary. Nondecreasing means weak monotonicity with respect to its statistic, matching the source's question.
-/
namespace OMA.S_mo_259598

def IsProbabilityMass {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def LikelihoodRatioMonotone {Ω : Type}
    (p₀ p₁ : Ω → ℝ) (T : Ω → ℝ) : Prop :=
  ∀ x y, T x ≤ T y → p₁ x / p₀ x ≤ p₁ y / p₀ y

/-- The proposed strict likelihood-ratio threshold separation
from a merely nondecreasing likelihood ratio. -/
theorem main :
    ∀ (Ω : Type) [Fintype Ω] (p₀ p₁ : Ω → ℝ) (T : Ω → ℝ) (k : ℝ),
      IsProbabilityMass p₀ →
      IsProbabilityMass p₁ →
      (∀ x, 0 < p₀ x) →
      LikelihoodRatioMonotone p₀ p₁ T →
      ∃ c : ℝ,
        (∀ x, k ≤ T x → c ≤ p₁ x / p₀ x) ∧
        (∀ x, T x < k → p₁ x / p₀ x < c) := by
  sorry

end OMA.S_mo_259598
