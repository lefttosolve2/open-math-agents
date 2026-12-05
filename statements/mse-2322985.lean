import Mathlib

/-!
# A group with ab = a^-1 b^-1 for all a, b is abelian

The question asks to show that a group in which `ab = a^{-1} b^{-1}` for all `a, b` is abelian.
Formalized here for an arbitrary group `G`.

Source: https://math.stackexchange.com/questions/2322985
-/

namespace OMA.S_mse_2322985

theorem main : ∀ (G : Type) [Group G], (∀ a b : G, a * b = a⁻¹ * b⁻¹) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_2322985
