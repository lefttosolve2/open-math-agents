import Mathlib

namespace OMA.S_mo_36617

/-- Eisenstein's Irreducibility Criterion: a primitive polynomial of positive degree over an
integral domain whose non-leading coefficients lie in a prime ideal `P`, leading coefficient
does not lie in `P`, and constant term does not lie in `P^2`, is irreducible. -/
theorem main :
    ∀ {R : Type} [CommRing R] [IsDomain R] {f : Polynomial R} {P : Ideal R},
      P.IsPrime → f.leadingCoeff ∉ P →
      (∀ n : ℕ, (n : WithBot ℕ) < f.degree → f.coeff n ∈ P) →
      0 < f.degree → f.coeff 0 ∉ P ^ 2 → f.IsPrimitive → Irreducible f := by
  sorry

end OMA.S_mo_36617
