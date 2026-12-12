import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Functional equation with Fourier transform and $\frac{1}{x} f(\frac{1}{x}) $

Source: https://mathoverflow.net/questions/414562
Question by Bertrand. Formalization credit: @momiji555.

This states the explicit existence question in the post: whether there are
continuous solutions on the open positive half-line other than the listed
power functions. Since the equation is homogeneous in f, other means not a
scalar multiple of a power, including the zero multiple. This excludes the
trivial rescalings of the displayed family. No classification is asserted.

The exponent and eigenvalue are complex, as indicated by Re(alpha) in the
source. Functions are represented on R but no condition uses their values
outside the open positive half-line. On positive real inputs, Complex.cpow
is the usual exp(alpha * log(x)).

The integral is the ordinary pointwise improper integral, not a totalized
integral over the whole half-line and not a distributional or L2 transform.
It is the limit of finite-interval integrals as the lower endpoint tends to
zero from above and the upper endpoint tends independently to infinity.
Thus no absolute integrability or additional decay hypothesis is imposed;
the power solutions mentioned in the source need only conditional convergence.
-/

namespace OMA.S_mo_414562

def FourierRelation (f : ℝ → ℂ) (eigenvalue : ℂ) : Prop :=
  ∀ x : ℝ, 0 < x →
    Filter.Tendsto
      (fun ab : ℝ × ℝ =>
        ∫ t in ab.1..ab.2,
          f t * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)))
      ((nhdsWithin (0 : ℝ) (Set.Ioi 0)) ×ˢ (Filter.atTop : Filter ℝ))
      (nhds (eigenvalue / (x : ℂ) * f (1 / x)))

def NotAScalarPower (f : ℝ → ℂ) : Prop :=
  ∀ c α : ℂ, ∃ x : ℝ, 0 < x ∧ f x ≠ c * Complex.cpow (x : ℂ) α

theorem main :
    ∃ eigenvalue : ℂ, ∃ f : ℝ → ℂ,
      ContinuousOn f (Set.Ioi 0) ∧ FourierRelation f eigenvalue ∧ NotAScalarPower f := by
  sorry

end OMA.S_mo_414562
