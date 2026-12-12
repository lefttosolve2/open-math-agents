import Mathlib

/-!
# a_n → L implies |a_n| → |L|

The question asks for a proof that `a_n → L` implies `|a_n| → |L|`.
Formalized here: for real sequences.

Source: https://math.stackexchange.com/questions/1449317
-/

namespace OMA.S_mse_1449317

theorem main : ∀ (a : ℕ → ℝ) (L : ℝ), Filter.Tendsto a Filter.atTop (nhds L) → Filter.Tendsto (fun n => |a n|) Filter.atTop (nhds |L|) := by
  sorry

end OMA.S_mse_1449317
