import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Real

namespace OMA.S_mo_320652

/- Source: Denis Serre, https://mathoverflow.net/questions/320652
Deane Yang's comment identifies f as the reciprocal of Gauss curvature
and gives the support-function volume formula. In the smooth strictly
convex planar case the corresponding angular equation is h″ + h = f.
We work with that support-function model and its area formula, and
eliminate h to give an exact iterated integral in the data f alone.
The two moment conditions cancel the two translation terms. This is
the two-dimensional case of the request for an explicit volume formula.
-/

noncomputable def supportArea (h f : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * π, h θ * f θ) / 2

noncomputable def kernel (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..θ, f t * sin (θ - t)

theorem main : ∀ (f h h₁ : ℝ → ℝ), Continuous f →
    (∀ θ, HasDerivAt h (h₁ θ) θ) →
    (∀ θ, HasDerivAt h₁ (f θ - h θ) θ) →
    (∫ θ in (0 : ℝ)..2 * π, cos θ * f θ) = 0 →
    (∫ θ in (0 : ℝ)..2 * π, sin θ * f θ) = 0 →
    supportArea h f = (∫ θ in (0 : ℝ)..2 * π, kernel f θ * f θ) / 2 := by
  sorry

end OMA.S_mo_320652
