import Mathlib

/-!
# tr(AABABB) = tr(AABBAB) for 2 × 2 matrices

The question: is `tr(AABABB) = tr(AABBAB)` for all `2 × 2` matrices `A`, `B`, and how does one prove it? Stated for `2 × 2` matrices over any commutative ring: yes. Writing out both traces in the eight entries gives the same polynomial.

Source: https://math.stackexchange.com/questions/29066
-/

namespace OMA.S_mse_29066

theorem main : ∀ (R : Type) [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R), (A * A * B * A * B * B).trace = (A * A * B * B * A * B).trace := by
  sorry

end OMA.S_mse_29066
