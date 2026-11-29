import Mathlib

namespace OMA.S_mo_208963

/-- Can every commutative ring of characteristic `p` (a ring in which `p = 0`, so that the
canonical map `ℤ → S` factors through `ℤ/pℤ`) be written as `R/(p)` for a commutative ring `R`
of characteristic zero (the canonical map `ℤ → R` is injective)? -/
theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (S : Type) [CommRing S], (p : S) = 0 →
      ∃ (R : Type) (_ : CommRing R), Function.Injective (Int.castRingHom R) ∧
        Nonempty ((R ⧸ Ideal.span {(p : R)}) ≃+* S) := by
  sorry

end OMA.S_mo_208963
