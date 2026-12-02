import Mathlib

/-! # A question on the induced morphism of arc schemes
https://mathoverflow.net/questions/370169

For the cusp, the normal-form basis is x^k y^l with l ≤ 1. Its pullbacks
are distinct powers u^(2k+3l), so the powers of the based-point ideal pull
back to a filtration spanned by precisely the basis terms of sufficient weight.
-/
namespace OMA.S_mo_370169
open PowerSeries
noncomputable def relation {R : Type} [CommRing R] (x y : PowerSeries R) : R :=
  2 * coeff 2 x * coeff 4 y - 3 * coeff 3 x * coeff 3 y

theorem main : (∀ (R : Type) [CommRing R] (u : PowerSeries R), coeff 0 u = 0 →
    relation (u^2) (u^3) = 0) ∧
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (x y : PowerSeries R),
      y^2 = x^3 ∧ (∀ k l : ℕ, l ≤ 1 → X^(2*k+3*l) ∣ x^k*y^l) ∧ relation x y ≠ 0 := by sorry
end OMA.S_mo_370169
