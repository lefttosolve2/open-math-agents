import Mathlib

/-!
MathOverflow 487140: Fourier transform of bounded W^{1,1} functions

Claim: Let f be a bounded function in W^{1,1}(R), represented by integrable
functions f, g : R -> R with f bounded and f b - f a = integral of g on [a, b]
for all a, b : R. Then the Fourier transform of f is integrable on R.

This claim is FALSE (disproved in the accompanying proof file).

Source: https://mathoverflow.net/questions/487140
Credit: @thechendev-tech
-/

namespace OMA.S_mo_487140

noncomputable def fourierTransformR (f : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))

theorem main :
    ∀ (f g : ℝ → ℝ),
      MeasureTheory.Integrable f →
      MeasureTheory.Integrable g →
      (∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M) →
      (∀ a b : ℝ, f b - f a = ∫ t in a..b, g t) →
      MeasureTheory.Integrable (fourierTransformR f) := by
  sorry

end OMA.S_mo_487140
