import Mathlib

/-!
# Squaring is an automorphism of an abelian group of odd order

The question asks to show that for an abelian group `G` of odd order, `φ(x) = x^2` is an automorphism of `G`.
Formalized here for a finite commutative group of odd order: there is a group automorphism `φ` with `φ x = x^2` for every `x`.

Source: https://math.stackexchange.com/questions/738500
-/

namespace OMA.S_mse_738500

theorem main : ∀ (G : Type) [CommGroup G] [Finite G], Odd (Nat.card G) → ∃ φ : G ≃* G, ∀ x, φ x = x ^ 2 := by
  sorry

end OMA.S_mse_738500
