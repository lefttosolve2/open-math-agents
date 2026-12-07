import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Upcrossing lemma and subharmonic functions

Source: https://mathoverflow.net/questions/464399
Author: an_ordinary_mathematician

Let `f` be a nonnegative subharmonic function defined on an open neighborhood `U ⊆ ℂ` of the closed
unit disc. For a threshold `lam > 0` and an angle `θ`, let `radialUpcrossings f lam θ` be the
number of radial `[0, lam]`-upcrossings of `f` along the ray `r ↦ r * exp (i * θ)` (`0 ≤ r < 1`),
i.e., the supremum of `N : ℕ` for which there exist `0 ≤ x₁ < y₁ < x₂ < y₂ < ⋯ < x_N < y_N < 1`
with `f (xⱼ * exp (i * θ)) = 0` and `lam ≤ f (yⱼ * exp (i * θ))`. Does the radial upcrossing
inequality
`∫⁻ θ in Set.Ico 0 (2 * Real.pi), radialUpcrossings f lam θ ≤
  ENNReal.ofReal (lam⁻¹ * ∫ θ in 0..2 * Real.pi, f (Complex.exp (θ * Complex.I)))`
hold for all such `U`, `f`, and `lam > 0`?
-/

namespace OMA.S_mo_464399

/-- A real-valued function `f` is subharmonic on `U ⊆ ℂ` if `U` is open, `f` is upper
semicontinuous on `U`, and on every closed disc `closedBall z r ⊆ U` of positive radius `r`,
`f z` does not exceed its circle average `Real.circleAverage f z r`. -/
def SubharmonicOn (f : ℂ → ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ UpperSemicontinuousOn f U ∧
    ∀ z ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall z r ⊆ U → f z ≤ Real.circleAverage f z r

/-- Along the ray of angle `θ`, `f` has at least `N` `[0, lam]`-upcrossings on `[0, 1)` if there
exist `0 ≤ x₁ < y₁ < x₂ < y₂ < ⋯ < x_N < y_N < 1` with `f(xᵢ exp(i θ)) = 0` and
`lam ≤ f(yᵢ exp(i θ))`. -/
def HasRadialUpcrossings (f : ℂ → ℝ) (lam θ : ℝ) (N : ℕ) : Prop :=
  ∃ x y : Fin N → ℝ,
    (∀ i, 0 ≤ x i ∧ x i < y i ∧ y i < 1) ∧
    (∀ i j, i < j → y i < x j) ∧
    (∀ i, f ((x i : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 ∧
      lam ≤ f ((y i : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))

/-- The radial `[0, lam]`-upcrossing count of `f` in direction `θ`, valued in `ENNReal` as the
supremum of all attained counts `N : ℕ` on `[0, 1)`. -/
noncomputable def radialUpcrossings (f : ℂ → ℝ) (lam θ : ℝ) : ENNReal :=
  ⨆ (N : ℕ) (_ : HasRadialUpcrossings f lam θ N), (N : ENNReal)

theorem main :
    ∀ (U : Set ℂ) (f : ℂ → ℝ) (lam : ℝ),
      Metric.closedBall (0 : ℂ) 1 ⊆ U →
      SubharmonicOn f U →
      (∀ z ∈ U, 0 ≤ f z) →
      0 < lam →
      (∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), radialUpcrossings f lam θ) ≤
        ENNReal.ofReal (lam⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          f (Complex.exp ((θ : ℂ) * Complex.I))) := by
  sorry

end OMA.S_mo_464399
