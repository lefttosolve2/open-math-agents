import Mathlib

/-!
# (A ∩ B) ∆ C = (A ∆ C) ∆ (A ∖ B)

The question: show `(A ∩ B) ∆ C = (A ∆ C) ∆ (A ∖ B)` using logical connectives. Stated for sets in any type, with `∆` the symmetric difference. Unfolding membership, both sides are the same propositional formula in `x ∈ A`, `x ∈ B`, `x ∈ C`.

Source: https://math.stackexchange.com/questions/1370474
-/

namespace OMA.S_mse_1370474

theorem main : ∀ (α : Type) (A B C : Set α), symmDiff (A ∩ B) C = symmDiff (symmDiff A C) (A \ B) := by
  sorry

end OMA.S_mse_1370474
