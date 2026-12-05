import Mathlib

/-! Source: https://mathoverflow.net/questions/386183 -/

namespace OMA.S_mo_386183

/-- Over a discrete valuation ring, the fraction field modulo the ring is an injective hull of the residue field. -/
theorem main : ∀ {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (π : R), Irreducible π →
    let S := (Algebra.linearMap R K).range
    Module.Injective R (K ⧸ S) ∧
      ∃ f : R →ₗ[R] (K ⧸ S), f.ker = Ideal.span {π} ∧
        (∀ x : K ⧸ S, x ∈ f.range ↔ π • x = 0) ∧
        ∀ x : K ⧸ S, x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ r • x ∈ f.range := by sorry

end OMA.S_mo_386183
