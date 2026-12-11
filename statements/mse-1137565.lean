import Mathlib

/-!
# If A Δ C ⊆ A Δ B, then A ∩ B ⊆ C

The question: prove that `A Δ C ⊆ A Δ B` implies `A ∩ B ⊆ C`. Stated for subsets of an arbitrary type. If `x ∈ A ∩ B` but `x ∉ C`, then `x ∈ A Δ C ⊆ A Δ B`, yet `x` is in both `A` and `B`, so not in `A Δ B`.

Source: https://math.stackexchange.com/questions/1137565
-/

namespace OMA.S_mse_1137565

theorem main : ∀ (α : Type) (A B C : Set α), symmDiff A C ⊆ symmDiff A B → A ∩ B ⊆ C := by
  sorry

end OMA.S_mse_1137565
