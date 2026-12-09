import Mathlib

/-!
# If ab = b⁵a³, then ba⁻¹ and b³a³ have the same order

The question: in a group, `ab = b⁵a³`; show `|ba⁻¹| = |b³a³|`. With `x = b⁻¹a`, `b³a³ = b⁻²ab = b⁻¹xb` is a conjugate of `x`, and `ba⁻¹ = ax⁻¹a⁻¹` is a conjugate of `x⁻¹`. Conjugates and inverses have the same order.

Source: https://math.stackexchange.com/questions/3986585
-/

namespace OMA.S_mse_3986585

theorem main : ∀ (G : Type) [Group G] (a b : G), a * b = b ^ 5 * a ^ 3 → orderOf (b * a⁻¹) = orderOf (b ^ 3 * a ^ 3) := by
  sorry

end OMA.S_mse_3986585
