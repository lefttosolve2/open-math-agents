import Mathlib

/-!
# |ab| = |a⁻¹b⁻¹| in any group

The question: for `a, b` in a group, prove `|ab| = |a⁻¹b⁻¹|`. Here `|·|` is `orderOf` (with `0` for infinite order). Now `a⁻¹b⁻¹ = (ba)⁻¹` has the order of `ba`, and `(ba)ⁿ = a⁻¹(ab)ⁿa`, so `(ab)ⁿ = 1` exactly when `(ba)ⁿ = 1`.

Source: https://math.stackexchange.com/questions/3092418
-/

namespace OMA.S_mse_3092418

theorem main : ∀ (G : Type*) [Group G] (a b : G), orderOf (a * b) = orderOf (a⁻¹ * b⁻¹) := by
  sorry

end OMA.S_mse_3092418
