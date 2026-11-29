import Mathlib

/-!
# Can a squarefree polynomial in K[x,y] not be squarefree in K[[x]][y]?

Source: https://mathoverflow.net/questions/287713

The question asks whether a polynomial `f ∈ K[x, y]` over a field `K` can be squarefree in
`K[x, y]` without remaining squarefree when viewed in `K[[x]][y]`. The answer is no: for any
field `K`, every squarefree polynomial in `K[x, y]` maps to a squarefree polynomial in
`K[[x]][y]`.

We formalize `K[x, y]` as `MvPolynomial (Fin 2) K` and `K[[x]][y]` as
`Polynomial (PowerSeries K)`, via the canonical `K`-algebra homomorphism sending `X 0 ↦ X`
(the formal power series indeterminate in `K[[x]]`) and `X 1 ↦ Y` (the polynomial
indeterminate over `K[[x]]`).
-/

namespace OMA.S_mo_287713

/-- The canonical ring homomorphism `K[x, y] →+* K[[x]][y]` sending `x` to `PowerSeries.X`
and `y` to `Polynomial.X`. -/
noncomputable def toPowerSeriesPoly (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →+* Polynomial (PowerSeries K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp PowerSeries.C)
    ![Polynomial.C PowerSeries.X, Polynomial.X]

/-- For every field `K` and every squarefree polynomial `f ∈ K[x, y]`, its image in
`K[[x]][y]` is also squarefree. -/
theorem main :
    ∀ (K : Type*) [Field K] (f : MvPolynomial (Fin 2) K),
      Squarefree f → Squarefree (toPowerSeriesPoly K f) := by
  sorry

end OMA.S_mo_287713
