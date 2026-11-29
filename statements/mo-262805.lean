import Mathlib

/-! Source: https://mathoverflow.net/questions/262805 -/

namespace OMA.S_mo_262805

open scoped LaurentPolynomial

noncomputable def evaluate (L : ℝ[T;T⁻¹]) (z : ℂ) : ℂ :=
  if h : z = 0 then 0 else LaurentPolynomial.eval₂ Complex.ofRealHom (Units.mk0 z h) L

def intersectionAngles (γ : Circle → ℂ) (r : ℝ) : Set ℝ :=
  {t | t ∈ Set.Icc 0 Real.pi ∧ (r : ℂ) * (Circle.exp t : ℂ) ∈ Set.range γ}

/-- On the upper semicircle, the Laurent values of the listed intersections
with the Jordan curve are strictly monotone in one direction. -/
theorem main : ∀ (L : ℝ[T;T⁻¹]) (γ : Circle → ℂ) (r : ℝ),
    Continuous γ → Function.Injective γ →
    (∀ w, γ w ≠ 0 ∧ (evaluate L (γ w)).im = 0) →
    0 < r → (∃ w, ‖γ w‖ < r) → (∃ w, r < ‖γ w‖) →
    0 ∈ intersectionAngles γ r → Real.pi ∈ intersectionAngles γ r →
    (intersectionAngles γ r).Finite →
    let values := fun t : ℝ => (evaluate L ((r : ℂ) * (Circle.exp t : ℂ))).re
    StrictMonoOn values (intersectionAngles γ r) ∨
      StrictAntiOn values (intersectionAngles γ r) := by sorry

end OMA.S_mo_262805
