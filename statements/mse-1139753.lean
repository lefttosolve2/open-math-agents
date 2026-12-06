import Mathlib

/-!
# Not every element of every group has a square root

The question: prove or disprove that in every group every element has a square root. Disproved: in `(ℤ, +)` (written multiplicatively) the element `1` is not `h + h` for any integer `h`.

Source: https://math.stackexchange.com/questions/1139753
-/

namespace OMA.S_mse_1139753

theorem main : ¬ ∀ (G : Type) [Group G] (g : G), ∃ h : G, h * h = g := by
  sorry

end OMA.S_mse_1139753
