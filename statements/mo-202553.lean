import Mathlib

/-!
# Are schemes which agree on open set and its complement equal?

Source: https://mathoverflow.net/questions/202553

Use the normal affine plane and let its open subset be the complement
of the origin. Schematic closure from this open is contraction from
the two principal localizations, expressed below by clearing a power
of each of the two coordinates. The hypersurfaces (x^2=0) and (xy=0)
are already closures. The closure of their open intersection is
(x=0), but their schematic intersection is thicker at the origin.
All three restrict to the same closed subscheme of the boundary.
-/

namespace OMA.S_mo_202553

abbrev R := MvPolynomial (Fin 2) ℚ

noncomputable def x : R := MvPolynomial.X 0

noncomputable def y : R := MvPolynomial.X 1

def fromOpen (I : Ideal R) : Set R :=
  {f | (∃ n : ℕ, x ^ n * f ∈ I) ∧ (∃ n : ℕ, y ^ n * f ∈ I)}

theorem main :
    let H₁ : Ideal R := Ideal.span {x ^ 2}
    let H₂ : Ideal R := Ideal.span {x * y}
    let Y : Ideal R := Ideal.span {x}
    let D : Ideal R := Ideal.span {x, y}
    fromOpen H₁ = (H₁ : Set R) ∧ fromOpen H₂ = (H₂ : Set R) ∧
      fromOpen (H₁ ⊔ H₂) = (Y : Set R) ∧ H₁ ⊔ H₂ ≠ Y ∧
      Y ⊔ D = D ∧ H₁ ⊔ D = D ∧ H₂ ⊔ D = D := by
  sorry

end OMA.S_mo_202553
