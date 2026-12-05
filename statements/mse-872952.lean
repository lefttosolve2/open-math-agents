import Mathlib

/-!
# A group is abelian iff (ab)⁻¹ = a⁻¹b⁻¹ for all a, b

The question: show that a group `G` is abelian if and only if `(ab)⁻¹ = a⁻¹b⁻¹` for all `a, b ∈ G` (inversion is a homomorphism). Since `(ab)⁻¹ = b⁻¹a⁻¹` always, the forward direction is commutativity of `a⁻¹, b⁻¹`; conversely apply the identity to `a⁻¹, b⁻¹` to get `ba = ab`.

Source: https://math.stackexchange.com/questions/872952
-/

namespace OMA.S_mse_872952

theorem main : ∀ (G : Type) [Group G], (∀ a b : G, a * b = b * a) ↔ ∀ a b : G, (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  sorry

end OMA.S_mse_872952
