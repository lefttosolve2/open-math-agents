import Mathlib

/-!
# a_n → 0 implies √a_n → 0

The question asks to prove that `lim a_n = 0` implies `lim √a_n = 0`.
Formalized here for real sequences.

Source: https://math.stackexchange.com/questions/1658712
-/

namespace OMA.S_mse_1658712

theorem main : ∀ a : ℕ → ℝ, Filter.Tendsto a Filter.atTop (nhds 0) → Filter.Tendsto (fun n => Real.sqrt (a n)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1658712
