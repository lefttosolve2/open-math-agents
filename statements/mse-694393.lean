import Mathlib

/-!
# A nonempty bounded set with sup S = inf S has exactly one element

The question: given that `S` is nonempty and `sup S = inf S`, prove that `S` has only one element. Stated for a nonempty subset of the reals that is bounded above and below (so that `sup S` and `inf S` exist). Every `y ∈ S` satisfies `inf S ≤ y ≤ sup S = inf S`, so all elements equal `sup S`.

Source: https://math.stackexchange.com/questions/694393
-/

namespace OMA.S_mse_694393

theorem main : ∀ S : Set ℝ, S.Nonempty → BddAbove S → BddBelow S → sSup S = sInf S → ∃ x : ℝ, S = {x} := by
  sorry

end OMA.S_mse_694393
