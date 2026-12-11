import Mathlib

/-!
# A group in which every element is its own inverse is abelian

The question asks about a group in which every element is its own inverse.
Formalized here: if `a * a = 1` for all `a`, then `a * b = b * a` for all `a, b`.

Source: https://math.stackexchange.com/questions/2671667
-/

namespace OMA.S_mse_2671667

theorem main : ∀ (G : Type) [Group G], (∀ a : G, a * a = 1) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_2671667
