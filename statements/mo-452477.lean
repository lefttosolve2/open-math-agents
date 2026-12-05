import Mathlib

/-! Source: https://mathoverflow.net/questions/452477 -/

namespace OMA.S_mo_452477

open MeasureTheory
open scoped ENNReal

def region (a b c d e f g : ℝ) : Set (ℝ × ℝ) :=
  {p | |(a*p.1 + b*p.2) * (c*p.1 + d*p.2) *
          (e*p.1^2 + f*p.1*p.2 + g*p.2^2)^2| ≤ 1}

noncomputable def angularArea (A : ℝ) : ℝ≥0∞ :=
  if A = 0 then ∞ else ENNReal.ofReal ((A⁻¹) ^ ((1 : ℝ)/3) / 2)

/-- The area cut out by a product of two linear forms and the square of a positive definite quadratic form is a one-dimensional angular integral. -/
theorem main : ∀ (a b c d e f g : ℝ), a*d - b*c ≠ 0 →
    (∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < e*x^2 + f*x*y + g*y^2) →
    volume (region a b c d e f g) =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        angularArea (|(a*Real.cos θ + b*Real.sin θ) * (c*Real.cos θ + d*Real.sin θ) *
          (e*(Real.cos θ)^2 + f*Real.cos θ*Real.sin θ + g*(Real.sin θ)^2)^2|) := by sorry

end OMA.S_mo_452477
