import Mathlib

/-!
# How localized can a polynomial be in the L1 norm?

The endpoint conjecture in the partial answer is expressed using the right
endpoint interval of length s. Reflection gives the corresponding left endpoint
version. Polynomials have real coefficients, and the ratio is taken for nonzero
polynomials so that its denominator is positive when 0 < s < 2.

Source: https://mathoverflow.net/questions/319193
-/

namespace OMA.S_mo_319193

open MeasureTheory Set

/-- The ratio of the L1 mass on S to the L1 mass on its complement in [-1, 1]. -/
noncomputable def localizationRatio (p : Polynomial ℝ) (S : Set ℝ) : ℝ :=
  (∫ x in S, |p.eval x|) / (∫ x in Icc (-1 : ℝ) 1 \ S, |p.eval x|)

theorem main :
    ∀ (n : ℕ) (s : ℝ), 0 < s → s < 2 →
      ∃ p : Polynomial ℝ, p ≠ 0 ∧ p.natDegree ≤ n ∧
        ∀ (S : Set ℝ), NullMeasurableSet S volume → S ⊆ Icc (-1 : ℝ) 1 →
          volume S = ENNReal.ofReal s →
          ∀ q : Polynomial ℝ, q ≠ 0 → q.natDegree ≤ n →
            localizationRatio q S ≤ localizationRatio p (Icc (1 - s) 1) := by
  sorry

end OMA.S_mo_319193
