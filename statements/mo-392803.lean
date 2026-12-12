import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From a diffusion's test expectations to the forward equation
Source: https://mathoverflow.net/questions/392803

No backward Feynman–Kac representation is needed. Fix an interior time t.
Write p s x for the marginal density, q for its time derivative at t,
A = μ(·,t) p(t,·), B = D(·,t) p(t,·), with D = σ²/2.

The two derivative inputs are differentiation of the density pairing
under the integral sign and Itô's formula in expectation on compactly
supported smooth tests (differentiated at t). Neither requires knowing
earlier densities from terminal data. Under the indicated regularity we
deduce the pointwise PDE by spatial integration by parts and separation
by smooth tests. This is a forward equation, not an inverse heat solver.
-/

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_392803

theorem main : ∀ (t : ℝ) (p : ℝ → ℝ → ℝ) (q A B : ℝ → ℝ),
    Continuous q → Differentiable ℝ A → Continuous (deriv A) →
    Differentiable ℝ B → Differentiable ℝ (deriv B) → Continuous (deriv (deriv B)) →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      HasDerivAt (fun s => ∫ x, φ x * p s x) (∫ x, φ x * q x) t ∧
      HasDerivAt (fun s => ∫ x, φ x * p s x)
        ((∫ x, deriv φ x * A x) + ∫ x, deriv (deriv φ) x * B x) t) →
    ∀ x, q x = -deriv A x + deriv (deriv B) x := by
  sorry

end OMA.S_mo_392803
