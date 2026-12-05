import Mathlib

/-!
# If a has order 5, then C(a) = C(a³)

The question: suppose `a` belongs to a group and `|a| = 5`. Prove that `C(a) = C(a³)`, where `C` is the centralizer. Stated elementwise: `g` commutes with `a` exactly when it commutes with `a³`. One direction is immediate; for the other, `(a³)² = a⁶ = a` since `a⁵ = 1`.

Source: https://math.stackexchange.com/questions/437051
-/

namespace OMA.S_mse_437051

theorem main : ∀ (G : Type*) [Group G] (a : G), orderOf a = 5 → ∀ g : G, (g * a = a * g ↔ g * a ^ 3 = a ^ 3 * g) := by
  sorry

end OMA.S_mse_437051
