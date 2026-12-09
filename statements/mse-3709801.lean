import Mathlib

/-!
# For a, b of odd order, a² and b² commute iff a and b commute

The question: `a` and `b` have odd order in a finite group; show `a²` and `b²` commute if and only if `a` and `b` commute. If `a` has order `2k + 1`, then `a = (a²)^(k+1)`, and likewise for `b`, so `a` and `b` are powers of `a²` and `b²`.

Source: https://math.stackexchange.com/questions/3709801
-/

namespace OMA.S_mse_3709801

theorem main : ∀ (G : Type) [Group G] [Finite G] (a b : G), Odd (orderOf a) → Odd (orderOf b) → (a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 ↔ a * b = b * a) := by
  sorry

end OMA.S_mse_3709801
