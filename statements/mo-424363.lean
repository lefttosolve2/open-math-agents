import Mathlib

/-!
# Change of variables and a radial Hermite integral in two dimensions
Source: https://mathoverflow.net/questions/424363
Credit: @treybeathard-jpg

This addresses the displayed formulas on MathOverflow. Let S be the
invertible real change of variables ξ = S r₁, and let D = S² be the
matrix written as ik Qₕ₁⁻¹. The reciprocal square root of det D is
the Jacobian for this substitution, including when det S is negative.
This real-plane rule applies when S acts on the real integration plane.
A complex substitution taking that plane elsewhere would require a
separate contour argument.

With the modulus as specified in the question, the positive exponent
in line two gives a divergent integral already at H₀ = 1. There is a
further obstruction independent of this sign or of missing prefactors.
Even with a decaying Gaussian and zero displacement, use the physicists'
H₂(r) = 4r² − 2 with r² = x² + y². The integral depends on the trace of
the inverse quadratic form as well as its determinant. The example at
the end compares two forms of determinant four.
-/

namespace OMA.S_mo_424363

open MeasureTheory Real Matrix

abbrev Plane := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def radial (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(a * z.1 ^ 2 + b * z.2 ^ 2)) * (4 * (z.1 ^ 2 + z.2 ^ 2) - 2)

noncomputable def form (a b : ℝ) : Mat := !![a, 0; 0, b]

theorem main :
    (∀ S D : Mat, S.det ≠ 0 → S ^ 2 = D → ∀ f : Plane → ℂ, Measurable f →
      (∫ r : Plane, f (S *ᵥ r)) = (Real.sqrt D.det)⁻¹ • (∫ ξ : Plane, f ξ)) ∧
    (∀ m : ℝ × ℝ → ℝ, ¬ Integrable (fun z => Real.exp (m z ^ 2))) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → Integrable (radial a b) ∧
      (∫ z : ℝ × ℝ, radial a b z) =
        Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / b) * (2 / a + 2 / b - 2)) ∧
    ((form 2 2).det = (form 1 4).det ∧
      (∫ z : ℝ × ℝ, radial 2 2 z) ≠ (∫ z : ℝ × ℝ, radial 1 4 z)) := by
  sorry

end OMA.S_mo_424363
