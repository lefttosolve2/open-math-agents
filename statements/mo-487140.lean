import Mathlib

/-!
# An integrable weak first derivative does not ensure an integrable Fourier transform
Source: https://mathoverflow.net/questions/487140

A bounded, integrable function with integrable weak first derivative can have a
nonintegrable Fourier transform. The counterexample is the convolution of an
interval indicator with a sum of normalized Gaussians. The Gaussian scales
are chosen so their Fourier multipliers give arbitrarily large lower bounds
for the integral of the modulus of the transformed convolution.

The integral representation f(x) − f(0) = ∫₀ˣ g(t) dt gives the absolutely
continuous representative with weak derivative g. The sufficient condition
in the second part uses two integrable classical derivatives. The comment
on the post suggests a related construction using trapezoids.
-/

namespace OMA.S_mo_487140

open MeasureTheory

theorem main :
    (∃ f g : ℝ → ℂ, Integrable f ∧ Integrable g ∧
      (∀ x : ℝ, f x - f 0 = ∫ t in (0 : ℝ)..x, g t) ∧
      (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧
      ¬ Integrable (FourierTransform.fourier f)) ∧
    (∀ f : ℝ → ℂ, Integrable f → Integrable (deriv f) → Differentiable ℝ f →
      Differentiable ℝ (deriv f) → Integrable (deriv (deriv f)) →
      Integrable (FourierTransform.fourier f)) := by
  sorry

end OMA.S_mo_487140
