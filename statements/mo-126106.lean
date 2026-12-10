import Mathlib

namespace OMA.S_mo_126106

/-!
MathOverflow 126106: Are there any nontrivial ring homomorphisms M_{n+1}(R) → M_n(R)?
https://mathoverflow.net/questions/126106

For any commutative ring R with identity and any n : ℕ, there are no nontrivial
(non-unital) ring homomorphisms M_{n+1}(R) → M_n(R).
-/

theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ)
      (φ : Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₙ+* Matrix (Fin n) (Fin n) R),
      φ = 0 := by
  sorry

end OMA.S_mo_126106
