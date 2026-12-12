import Mathlib

/-!
# No group of order 8 is simple

The question asks to show that groups of order 8 are not simple.
Formalized here as: a group `G` with `Nat.card G = 8` is not an `IsSimpleGroup`.

Source: https://math.stackexchange.com/questions/377289
-/

namespace OMA.S_mse_377289

theorem main : ∀ (G : Type) [Group G], Nat.card G = 8 → ¬ IsSimpleGroup G := by
  sorry

end OMA.S_mse_377289
