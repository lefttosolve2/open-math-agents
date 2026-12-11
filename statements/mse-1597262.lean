import Mathlib

/-!
# A convergent sequence is a constant plus a null sequence

The question asks whether every convergent sequence is the sum of a constant sequence and a null sequence.
Formalized here for real sequences: it holds.

Source: https://math.stackexchange.com/questions/1597262
-/

namespace OMA.S_mse_1597262

theorem main : ∀ a : ℕ → ℝ, (∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L)) → ∃ (c : ℝ) (z : ℕ → ℝ), Filter.Tendsto z Filter.atTop (nhds 0) ∧ ∀ n, a n = c + z n := by
  sorry

end OMA.S_mse_1597262
