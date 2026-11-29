import Mathlib

/-! Source: https://mathoverflow.net/questions/506166 -/

namespace OMA.S_mo_506166

open scoped Cardinal

/-- The image of the intersection in the quotient by the product is its quotient
by the product, since the product is contained in the intersection. -/
def intersectionQuotient {R : Type} [CommRing R] (I J : Ideal R) : Set (R ⧸ (I * J)) :=
  (Ideal.Quotient.mk (I * J)) '' (↑(I ⊓ J) : Set R)

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] (a b : R), a ≠ 0 → b ≠ 0 →
    let I : Ideal R := Ideal.span {a}
    let J : Ideal R := Ideal.span {b}
    #(intersectionQuotient I J) ≤ #(R ⧸ (I + J)) := by sorry

end OMA.S_mo_506166
