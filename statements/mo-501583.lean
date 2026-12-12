import Mathlib

/-!
# The two primes above a split rational prime in a CM Kummer extension

Source: https://mathoverflow.net/questions/501583 (Arindam)
Credit: @asternberg

At the conjugate prime, factor a CM scalar α with unit differential
through the ideal isogeny. The scalar differential is the product of
the two linear coefficients. The first conclusion supplies a two-sided
formal inverse. The second gives the inertia test for division points:
conjugate points in the same fibre have the same reduction, and reduction
is injective there when the kernel misses the formal neighbourhood.

For the total ramification claim take F=ℚ(√−7), p=2, and the 53 twist
of the CM curve with j=−3375. Its short coordinates satisfy
Y²=X³−35·53² X−98·53³. Use P=(583,11236).
The integral model below is obtained by X=4x−53, Y=8y+4x.
For r²+7r+14=0 the dual kernel has short X-coordinate 53r at
the place with r=23 mod 32. The two-isogeny descent element
53(11−r) is nonsquare in F, but square at this place.
-/

namespace OMA.S_mo_501583

def curve : WeierstrassCurve ℤ := ⟨1,-40,0,-2*53^2,-53^3⟩
def rhs (x : ℤ) := x^3 - 35*53^2*x - 98*53^3

/-- Squaring u+v r in the basis (1,r) and comparing coefficients. -/
def globalSquare : Prop :=
  ∃ u v : ℚ, u^2 - 14*v^2 = 53*11 ∧ 2*u*v - 7*v^2 = -53

theorem main :
    (∀ (R : Type) [CommRing R] (f : PowerSeries R) (b : R),
      f.constantCoeff = 0 → IsUnit (b * f.coeff 1) →
      ∃ g : PowerSeries R, g.constantCoeff = 0 ∧
        f.subst g = PowerSeries.X ∧ g.subst f = PowerSeries.X) ∧
    (∀ (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      (φ : X →+ Y) (red : X →+ Z), (∀ x, red x = 0 → φ x = 0 → x = 0) →
      ∀ x y, red x = red y → φ x = φ y → x=y) ∧
    (curve.Δ = -7^3*53^6 ∧ curve.c₄^3 = -3375*curve.Δ ∧
      (∀ x y : ℤ, (8*y+4*x)^2-rhs (4*x-53) =
        64*(y^2+x*y-(x^3-40*x^2-2*53^2*x-53^3)))) ∧
    ((11236:ℤ)^2 = rhs 583 ∧ 2*11236*(41:ℤ) = 3*583^2-35*53^2 ∧
      (41:ℤ)^2-2*583=515 ∧ (41:ℤ)*(583-515)-11236 = -8448 ∧
      (-8448:ℤ)^2 = rhs 515 ∧ (3:ℤ) ∣ (-8448:ℤ) ∧ ¬ (3:ℤ) ∣ curve.Δ) ∧
    ¬globalSquare ∧
    ∃ r z s : ℤ_[2], r = 23 + 32*z ∧ r^2 + 7*r + 14 = 0 ∧ s^2 = 53*(11-r) := by
  sorry

end OMA.S_mo_501583
