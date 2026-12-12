import Mathlib

/-!
# A non-abelian group has at least 6 elements

The question asks to prove that a non-abelian group has at least `6` elements.
Formalized here for finite groups: if some pair of elements does not commute, the order is at least `6`.

Source: https://math.stackexchange.com/questions/2376630
-/

namespace OMA.S_mse_2376630

theorem main : ∀ (G : Type) [Group G] [Fintype G], (∃ a b : G, a * b ≠ b * a) → 6 ≤ Fintype.card G := by
  sorry

end OMA.S_mse_2376630
