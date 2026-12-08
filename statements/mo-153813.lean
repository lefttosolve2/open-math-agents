import Mathlib

/-!
# Smallest-volume event of probability at least 1 - alpha (highest density region)
Source: https://mathoverflow.net/questions/153813
The asker has a probability measure P on R^n and wants to minimize vol(A) subject to
P(A) >= 1 - alpha, and asks whether this is a standard, meaningful problem.
Answer (the classical Neyman-Pearson / highest-density-region principle): when P has a density p
whose level sets {p = t}, t > 0, are Lebesgue-null, then for every alpha in (0,1) there is a
level t > 0 such that the superlevel set {p >= t} has probability exactly 1 - alpha, and it has
the smallest Lebesgue volume among all Borel sets A with P(A) >= 1 - alpha.
-/

namespace OMA.S_mo_153813

open MeasureTheory
open scoped ENNReal NNReal

theorem main : ∀ (n : ℕ) (p : (Fin n → ℝ) → ℝ≥0∞), Measurable p →
    ∫⁻ x, p x = 1 →
    (∀ t : ℝ≥0, 0 < t → volume {x | p x = (t : ℝ≥0∞)} = 0) →
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ t : ℝ≥0, 0 < t ∧
        (volume.withDensity p) {x | (t : ℝ≥0∞) ≤ p x} = ENNReal.ofReal (1 - α) ∧
        ∀ A : Set (Fin n → ℝ), MeasurableSet A →
          ENNReal.ofReal (1 - α) ≤ (volume.withDensity p) A →
            volume {x | (t : ℝ≥0∞) ≤ p x} ≤ volume A := by
  sorry

end OMA.S_mo_153813
