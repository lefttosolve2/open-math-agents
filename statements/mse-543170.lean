import Mathlib

/-!
# x -> x^-1 is an isomorphism from G to the opposite group G*

The question asks for a proof that `φ(x) = x⁻¹` is an isomorphism from `G` to the group `G*` with the same
elements and the operation `a * b = ba`.
Formalized here: there is a group isomorphism from `G` to the opposite group sending `x` to `x⁻¹`.

Source: https://math.stackexchange.com/questions/543170
-/

namespace OMA.S_mse_543170

theorem main : ∀ (G : Type) [Group G], ∃ φ : G ≃* Gᵐᵒᵖ, ∀ x, φ x = MulOpposite.op x⁻¹ := by
  sorry

end OMA.S_mse_543170
