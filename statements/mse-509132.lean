import Mathlib

/-!
# If ab ≠ ba, then aba ≠ e

The question: if `a` and `b` are group elements with `ab ≠ ba`, prove that `aba ≠ e`. If `aba = e`, then both `ab` and `ba` equal `a⁻¹`.

Source: https://math.stackexchange.com/questions/509132
-/

namespace OMA.S_mse_509132

theorem main : ∀ (G : Type*) [Group G] (a b : G), a * b ≠ b * a → a * b * a ≠ 1 := by
  sorry

end OMA.S_mse_509132
