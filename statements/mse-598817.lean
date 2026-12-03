import Mathlib

/-!
# A group with a = a^{-1} for all a is abelian

The question asks to prove that a group in which `a = a⁻¹` for every `a` is abelian.
Formalized here: for a group `G` with `a = a⁻¹` for all `a`, `a * b = b * a` for all `a b`.

Source: https://math.stackexchange.com/questions/598817
-/

namespace OMA.S_mse_598817

theorem main : ∀ (G : Type) [Group G], (∀ a : G, a = a⁻¹) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_598817
