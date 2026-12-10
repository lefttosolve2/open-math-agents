import Mathlib

namespace OMA.S_mo_6651

/-- Gauss's Lemma for irreducible polynomials over `ℤ`: a primitive integer polynomial
is irreducible in `ℤ[X]` if and only if its image in `ℚ[X]` is irreducible. -/
theorem main :
    ∀ p : Polynomial ℤ, p.IsPrimitive →
      (Irreducible p ↔ Irreducible (Polynomial.map (algebraMap ℤ ℚ) p)) := by
  sorry

end OMA.S_mo_6651
