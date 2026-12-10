import Mathlib

namespace OMA.S_mo_15460

/-- Eisenstein's Irreducibility Criterion: a primitive polynomial `f` of positive degree over an
integral domain `R` whose leading coefficient lies outside a prime ideal `P`, whose lower
coefficients lie in `P`, and whose constant term lies outside `P ^ 2`, is irreducible. -/
theorem main :
    ∀ {R : Type} [CommRing R] [IsDomain R] {f : Polynomial R} {P : Ideal R},
      P.IsPrime → f.leadingCoeff ∉ P → (∀ n, n < f.natDegree → f.coeff n ∈ P) →
      0 < f.natDegree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by
  sorry

end OMA.S_mo_15460
