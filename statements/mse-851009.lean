import Mathlib

/-!
# A group with x^3 = x for all x is abelian

The question asks for a proof that a group in which `x^3 = x` for every element `x` is abelian.
Formalized here: if `G` is a group with `x ^ 3 = x` for all `x`, then `a * b = b * a` for all `a b`.

Source: https://math.stackexchange.com/questions/851009
-/

namespace OMA.S_mse_851009

theorem main : ∀ (G : Type) [Group G], (∀ x : G, x ^ 3 = x) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_851009
