import Mathlib

/-!
# ℝ ∖ {0} is open, dense and proper, and A + A = ℝ for every open dense A ⊆ ℝ

The question: is there an open dense subset of `ℝ` other than `ℝ` itself? The surrounding exercise, that every open dense `A ⊆ ℝ` has `{x + y : x, y ∈ A} = ℝ`, is stated as well. The example is `ℝ ∖ {0}`. For the exercise, `z − A` is open and dense, so it meets the open dense set `A` in some `x`, and `x + (z − x) = z`.

Source: https://math.stackexchange.com/questions/542344
-/

namespace OMA.S_mse_542344

theorem main : (∃ A : Set ℝ, IsOpen A ∧ Dense A ∧ A ≠ Set.univ) ∧ ∀ A : Set ℝ, IsOpen A → Dense A → ∀ z : ℝ, ∃ x ∈ A, ∃ y ∈ A, x + y = z := by
  sorry

end OMA.S_mse_542344
