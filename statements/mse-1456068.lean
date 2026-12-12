import Mathlib

/-!
# (A ∖ B) ∆ (C ∖ D) ⊆ (A ∆ C) ∪ (B ∆ D)

The question: for `A, B, C, D ⊆ X`, show `(A ∖ B) ∆ (C ∖ D) ⊆ (A ∆ C) ∪ (B ∆ D)`. Stated for sets in any type, with `∆` the symmetric difference. If `x ∈ A ∖ B` and `x ∉ C ∖ D`, then `x ∉ C` (so `x ∈ A ∆ C`) or `x ∈ D` (so `x ∈ B ∆ D`); the other case is symmetric.

Source: https://math.stackexchange.com/questions/1456068
-/

namespace OMA.S_mse_1456068

theorem main : ∀ (α : Type) (A B C D : Set α), symmDiff (A \ B) (C \ D) ⊆ symmDiff A C ∪ symmDiff B D := by
  sorry

end OMA.S_mse_1456068
