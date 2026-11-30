import Mathlib

/-!
# Continuous rational functions on open subsets of real affine space are arc-analytic

MathOverflow 278008, first question and its follow-up about open balls. https://mathoverflow.net/a/278250

A continuous function on an open subset of real affine space that agrees with a rational
function on the nonvanishing locus of its denominator is analytic along
every real analytic arc, including arcs contained in that zero set.
-/

namespace OMA.S_mo_278008

theorem main :
    ∀ (n : ℕ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
      (p q : MvPolynomial (Fin n) ℝ),
      IsOpen U → ContinuousOn f U → q ≠ 0 →
      (∀ x ∈ U, q.eval x ≠ 0 → f x = p.eval x / q.eval x) →
      ∀ (γ : ℝ → Fin n → ℝ) (t : ℝ),
        γ t ∈ U → AnalyticAt ℝ γ t → AnalyticAt ℝ (f ∘ γ) t := by
  sorry

end OMA.S_mo_278008
