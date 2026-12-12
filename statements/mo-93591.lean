import Mathlib

/-!
# A prescribed transpose involution on a false elliptic curve

Source: https://mathoverflow.net/questions/93591 (Nicolás)
Credit: @asternberg

We keep the involution fixed, as in both questions. A counterexample
certificate works simultaneously in characteristic zero and in every
positive characteristic. Take a prime p = 4m + 3 different from the
characteristic (3 or 7 suffices). On E², E with Gaussian multiplication,
the two matrices I,J below realize (-1,p). The extra integral matrix W
represents (1+I)(1+J)/2, completing the order of reduced discriminant 2p.
The involution I* = -I, J* = J is transpose in a real splitting and is
realized by the positive Hermitian matrix H. The formulas work universally
in a ring containing a square root z of -1. Conjugation substitutes -z.

A principal polarization would give a perfect alternating Weil pairing
on the four-dimensional geometric p-torsion, making I skew-adjoint and
J self-adjoint. Here J is nonzero (its square on E² is multiplication
by p and its displayed matrix has a unit entry). The second assertion
excludes this even for arbitrary actions with the indicated relations.
Thus the certificate uses an obstruction to *any* compatible principal
polarization, including ones outside the displayed matrix algebra.
-/

namespace OMA.S_mo_93591

open Matrix

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

def I {R : Type} [CommRing R] (z : R) : Mat R := !![z, 1+z; 0, -z]
def J {R : Type} [CommRing R] (m z : R) : Mat R :=
  !![-1, (2*m+1)*(1-z); 1+z, 1]
def W {R : Type} [CommRing R] (m z : R) : Mat R :=
  !![z, 2*m+2+z; 1, 1-z]
def H {R : Type} [CommRing R] (m z : R) : Mat R :=
  !![2, 1-z; 1+z, 4*m+4]

abbrev Torsion (p : ℕ) := Fin 4 → ZMod p

theorem main :
    (∀ (R : Type) [CommRing R] (m z : R), z^2 = -1 →
      I z * I z = -1 ∧ J m z * J m z = (4*m+3) • (1 : Mat R) ∧
      J m z * I z = -(I z * J m z) ∧
      (1 + I z) * (1 + J m z) = W m z + W m z ∧
      (I (-z))ᵀ * H m z = -(H m z * I z) ∧
      (J m (-z))ᵀ * H m z = H m z * J m z ∧
      (H m z).det = 2*(4*m+3)) ∧
    ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      ∀ (i j : Module.End (ZMod p) (Torsion p)), j ≠ 0 →
      (∀ x, i (i x) = -x) → (∀ x, j (j x) = 0) →
      (∀ x, j (i x) = -i (j x)) →
      ¬ ∃ B : LinearMap.BilinForm (ZMod p) (Torsion p),
        B.IsAlt ∧ B.Nondegenerate ∧
        (∀ x y, B (i x) y = - B x (i y)) ∧
        (∀ x y, B (j x) y = B x (j y)) := by
  sorry

end OMA.S_mo_93591
