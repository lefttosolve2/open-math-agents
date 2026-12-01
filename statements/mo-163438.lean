import Mathlib

/-!
# f, f̂ ∈ L^p ∩ L^∞ implies f ∈ B(ℝ) (algebra of Fourier-Stieltjes transforms)?

Source: https://mathoverflow.net/questions/163438
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- Functions are f : ℝ → ℂ; L^p membership is MemLp f p for p : ℝ≥0∞, and L^∞ is MemLp f ⊤.
- The Fourier transform is Mathlib 𝓕 (FourierTransform.fourier, the Real instance), ∫ e^{-2πi x y} f(x) dx, the source's convention; it is taken as a Lebesgue integral, so f is also required to be integrable (this only shrinks X_p, so the claim X_p ⊆ B stated here is weaker than the source's).
- A bounded complex Borel measure is written by its Jordan decomposition μ₁ - μ₂ + i(μ₃ - μ₄) with four finite positive Borel measures; its Fourier-Stieltjes transform is the corresponding combination of ∫ e^{-2πi x y} dμ_j(x).
- B(ℝ) is the set of functions equal everywhere to such a transform.
- f ∈ L^p is an a.e. class, so f ∈ B means: f agrees almost everywhere with some member of B.
- The question asks whether X_p ⊆ B holds for some p with 1 < p ≤ ∞; the statement is that existence claim.
-/

namespace OMA.S_mo_163438

open MeasureTheory Complex

/-- The Fourier-Stieltjes transform kernel `e^{-2πi x y}`. -/
noncomputable def kern (y x : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * x * y : ℝ) * Complex.I)

/-- `g ∈ B(ℝ)`: `g` is the Fourier-Stieltjes transform of a bounded complex Borel measure. -/
def InB (g : ℝ → ℂ) : Prop :=
  ∃ μ₁ μ₂ μ₃ μ₄ : Measure ℝ, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ IsFiniteMeasure μ₃ ∧
    IsFiniteMeasure μ₄ ∧ ∀ y, g y = ((∫ x, kern y x ∂μ₁) - ∫ x, kern y x ∂μ₂) +
      Complex.I * ((∫ x, kern y x ∂μ₃) - ∫ x, kern y x ∂μ₄)

/-- `f ∈ X_p`. -/
def InX (p : ENNReal) (f : ℝ → ℂ) : Prop :=
  Integrable f ∧ MemLp f p ∧ MemLp f ⊤ ∧ MemLp (FourierTransform.fourier f) p ∧
    MemLp (FourierTransform.fourier f) ⊤

/-- The exact claim of the source, same quantifiers, ranges and conventions. -/
theorem main : ∃ p : ENNReal, 1 < p ∧ ∀ f : ℝ → ℂ, InX p f → ∃ g, InB g ∧ f =ᵐ[volume] g := by
  sorry

end OMA.S_mo_163438
