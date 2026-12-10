import Mathlib

/-!
# Does there exist a curve of degree 11 having 15 triple points?

Source: https://mathoverflow.net/questions/98438
Credit: @bufoproover

Is there an irreducible curve of degree 11 in the projective plane with
15 triple points? The source notes that the genus calculation
`(11 - 1)(11 - 2)/2 - 15 * 3 = 0` would force the curve to be rational
and smooth away from those points. These are consequences, not additional
requirements on a solution.

We work over the complex numbers. A solution consists of an irreducible
homogeneous polynomial of degree 11 in coordinates indexed by `Fin 3`
and 15 pairwise distinct projective points indexed by `Fin 15`, with no
general-position requirement. At each point, choose a coordinate `k`
that is nonzero on a representative `v`. Set that coordinate to 1 and
substitute `X j + v j / v k` for each remaining coordinate `j`, so that
the point is at the origin. A triple point means that the components
of degrees 0, 1, and 2 of the resulting polynomial vanish and the
component of degree 3 does not vanish. The three tangent directions
are not required to be distinct.
-/

namespace OMA.S_mo_98438

noncomputable def localEquation (F : MvPolynomial (Fin 3) ℂ)
    (p : Projectivization ℂ (Fin 3 → ℂ)) (k : Fin 3) :
    MvPolynomial {j : Fin 3 // j ≠ k} ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun j =>
      if h : j = k then 1
      else MvPolynomial.X ⟨j, h⟩ + MvPolynomial.C (p.rep j / p.rep k)) F

def IsTriplePoint (F : MvPolynomial (Fin 3) ℂ)
    (p : Projectivization ℂ (Fin 3 → ℂ)) : Prop :=
  ∃ k : Fin 3,
    let g := localEquation F p k
    p.rep k ≠ 0 ∧
      (∀ n : ℕ, n < 3 → MvPolynomial.homogeneousComponent n g = 0) ∧
      MvPolynomial.homogeneousComponent 3 g ≠ 0

theorem main :
    ∃ (F : MvPolynomial (Fin 3) ℂ)
      (p : Fin 15 → Projectivization ℂ (Fin 3 → ℂ)),
      Irreducible F ∧ F.IsHomogeneous 11 ∧ Function.Injective p ∧
        (∀ i : Fin 15, IsTriplePoint F (p i)) := by
  sorry

end OMA.S_mo_98438
