import Mathlib

/-!
# x²ax = a⁻¹ is solvable exactly when a is a cube

The question: if `G` is a group, show that `x² a x = a⁻¹` has a solution if and only if `a` is a cube in `G`. If `x² a x = a⁻¹`, then `x² a x a = 1` and `(xa)³ = x⁻¹ (x² a x a)(xa) = a`. Conversely, if `a = y³`, then `x = y⁻²` works.

Source: https://math.stackexchange.com/questions/567845
-/

namespace OMA.S_mse_567845

theorem main : ∀ (G : Type*) [Group G] (a : G), (∃ x : G, x ^ 2 * a * x = a⁻¹) ↔ ∃ y : G, a = y ^ 3 := by
  sorry

end OMA.S_mse_567845
