import Mathlib

/-!
# If (ab)² = a²b² for all a, b in a group G, then G is abelian

The question: if `G` is a group with `(ab)² = a²b²` for all `a, b`, show `G` is abelian. `abab = aabb`; cancelling `a` on the left and `b` on the right gives `ba = ab`.

Source: https://math.stackexchange.com/questions/1624012
-/

namespace OMA.S_mse_1624012

theorem main : ∀ (G : Type) [Group G], (∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_1624012
