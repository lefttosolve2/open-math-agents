import Mathlib

namespace OMA.S_mo_232132

/-- Cayley–Hamilton Theorem: every square matrix `A` over a commutative ring `R` is a root of
its own characteristic polynomial. -/
theorem main :
    ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n R),
      Polynomial.aeval A A.charpoly = 0 := by
  sorry

end OMA.S_mo_232132
