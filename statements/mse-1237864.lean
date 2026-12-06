import Mathlib

/-!
# If S is bounded above, then {1 − s : s ∈ S} is bounded below

The question: let `S ⊆ ℝ` be nonempty and bounded above, and `S̄ = {1 − s : s ∈ S}`; prove that `S̄` is bounded below. (Nonemptiness is not needed.) If `s ≤ M` for all `s ∈ S`, then `1 − s ≥ 1 − M`.

Source: https://math.stackexchange.com/questions/1237864
-/

namespace OMA.S_mse_1237864

theorem main : ∀ S : Set ℝ, BddAbove S → BddBelow ((fun s => 1 - s) '' S) := by
  sorry

end OMA.S_mse_1237864
