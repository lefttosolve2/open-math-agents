import Mathlib

/-!
# Does there exist a curve of degree 11 having 15 triple points?

Source: https://mathoverflow.net/questions/98438
Credit: @nlhoahiep

Question, as the source states it: "Does there exist an irreducible curve of degree 11 in the
projective plane which would have 15 triple points?"

Conventions (standard readings, none stated otherwise in the source):
* "In the projective plane" is taken over `ℂ` (the complex projective plane
  `Projectivization ℂ (Fin 3 → ℂ)`), which by the Lefschetz principle is equivalent to any
  algebraically closed field of characteristic `0`.
* An irreducible plane projective curve of degree `11` is represented by an irreducible
  homogeneous polynomial `F : MvPolynomial (Fin 3) ℂ` of degree `11` (`F.IsHomogeneous 11` and
  `Irreducible F`, which excludes `F = 0` and ensures `V(F)` is reduced and irreducible of
  degree `11`).
* "15 triple points" means `15` distinct points in `ℙ²(ℂ)` (proper, not infinitely near),
  encoded by an injective map `p : Fin 15 → Projectivization ℂ (Fin 3 → ℂ)`.
* A "triple point" means a point of multiplicity `3` (not requiring it to be ordinary, i.e., not
  requiring three distinct tangents): `F` and all formal partial derivatives (`MvPolynomial.pderiv`)
  of orders `1` and `2` vanish at a representative `(p i).rep`, while at least one partial
  derivative of order `3` does not vanish there. By homogeneity of `F` and `char ℂ = 0`, this is
  independent of the chosen representative and agrees with having multiplicity `3` in any affine
  chart containing `p i`. (As the source remarks, by the genus-degree formula an irreducible
  degree-11 curve with 15 triple points is automatically smooth at all other points, so having
  at least 15 triple points is equivalent to having exactly 15 triple points and no other
  singularities.)

`main` states the positive answer.
-/

namespace OMA.S_mo_98438

/-- `IsTriplePoint F v` holds when `F` and all its first and second formal partial derivatives
vanish at `v`, and at least one third formal partial derivative does not vanish at `v`. For a
homogeneous polynomial `F` of degree `11` over `ℂ` and a nonzero `v`, this is equivalent to
the projective curve `V(F)` having multiplicity `3` at `[v] ∈ ℙ²(ℂ)`. -/
def IsTriplePoint (F : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) : Prop :=
  MvPolynomial.eval v F = 0 ∧
  (∀ i : Fin 3, MvPolynomial.eval v (MvPolynomial.pderiv i F) = 0) ∧
  (∀ i j : Fin 3, MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.pderiv j F)) = 0) ∧
  (∃ i j k : Fin 3, MvPolynomial.eval v
    (MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k F))) ≠ 0)

theorem main :
    ∃ (F : MvPolynomial (Fin 3) ℂ) (p : Fin 15 → Projectivization ℂ (Fin 3 → ℂ)),
      F.IsHomogeneous 11 ∧ Irreducible F ∧ Function.Injective p ∧
      ∀ i : Fin 15, IsTriplePoint F (p i).rep := by
  sorry

end OMA.S_mo_98438
