import Mathlib

namespace OMA.S_mo_484365

/-- In a commutative Artinian local ring with maximal ideal `m` and
`m^(n+1) = 0`, the socle `(0 : m)` equals `m^n` exactly when every
minimal nonzero ideal is contained in `m^n`. -/
theorem main : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (n : ℕ),
    let m := IsLocalRing.maximalIdeal R
    m ^ (n + 1) = ⊥ →
      ((⊥ : Ideal R).colon (m : Set R) = m ^ n ↔
        ∀ I : Ideal R, IsAtom I → I ≤ m ^ n) := by
  sorry

end OMA.S_mo_484365
