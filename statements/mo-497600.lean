import Mathlib

/-!
# A singular twisted canonical locus with positive and negative entries
Source: https://mathoverflow.net/questions/497600 (Matthias)
Credit: @asternberg

In characteristic two take Y²Z+tXYZ+YZ²=X³. Its discriminant is
1+t³. For markings of type (2,2,−2,−2) the map given by the half
divisor is smooth onto the elliptic curve locally. The condition
is that its image be fixed by negation. In the chart Y=1 the fixed
ideal becomes x²(t+x²) up to a unit. Even the reduced equation
x(t+x²) has a first order tangent that cannot lift to order two.
-/
namespace OMA.S_mo_497600
open PowerSeries
theorem main :
    (∀ (R : Type) [CommRing R] [CharP R 2] (x z t : R),
      z+t*x*z+z^2=x^3 →
      (z+t*x)*(1+z) = x*(t+x^2) ∧ z*(1+t*x+z) = x^3 ∧
      x*(z+t*x)*(1+z) = x^2*(t+x^2)) ∧
    ∀ (R : Type) [CommRing R] [Nontrivial R],
      (X:R⟦X⟧)^2 ∣ X*(X+X^2) ∧
      ∀ a b : R⟦X⟧, let x := X+X^2*a;
                         let t := X+X^2*b;
                         ¬ X^3 ∣ x*(t+x^2) := by
  sorry
end OMA.S_mo_497600
