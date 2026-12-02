import Mathlib

/-!
# An increasing bounded function has a limit

The question asks for a proof that the limit exists for an increasing and bounded function.
Formalized here: a monotone, bounded-above `f : ℝ → ℝ` tends to some limit at `+∞`.

Source: https://math.stackexchange.com/questions/757079
-/

namespace OMA.S_mse_757079

theorem main : ∀ f : ℝ → ℝ, Monotone f → BddAbove (Set.range f) → ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_757079
