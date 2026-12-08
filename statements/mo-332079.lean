import Mathlib

/-!
# Plane curves of degree d through d points of a line over a finite field
Source: https://mathoverflow.net/questions/332079
The asker fixes d rational points on a line of the projective plane over F_q and asks how many degree d
curves pass through them. Here a degree d plane curve is a point of the projective space of the F-vector space
of homogeneous polynomials of degree d in three variables (an effective divisor, not necessarily reduced
or irreducible). Claim: for any d distinct points on a line, the d conditions are independent, so the number
of such curves is exactly (q^(C(d+2,2) - d) - 1)/(q - 1), where q = |F|.
-/

namespace OMA.S_mo_332079

open MvPolynomial

/-- Homogeneous polynomials of degree `d` in three variables vanishing at the given projective points. -/
noncomputable def curveSpace (F : Type) [Field F] (d : ℕ) (pts : Fin d → Projectivization F (Fin 3 → F)) :
    Submodule F (MvPolynomial (Fin 3) F) :=
  homogeneousSubmodule (Fin 3) F d ⊓
    ⨅ i, LinearMap.ker ((MvPolynomial.aeval (pts i).rep).toLinearMap)

theorem main : ∀ (F : Type) [Field F] [Fintype F] (d : ℕ)
    (pts : Fin d → Projectivization F (Fin 3 → F)),
    Function.Injective pts → (∀ i, (pts i).rep 2 = 0) →
    Nat.card (Projectivization F (curveSpace F d pts)) =
      (Fintype.card F ^ (Nat.choose (d + 2) 2 - d) - 1) / (Fintype.card F - 1) := by
  sorry

end OMA.S_mo_332079
