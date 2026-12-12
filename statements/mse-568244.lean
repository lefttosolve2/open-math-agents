import Mathlib

/-!
# A decreasing continuous real function has a unique fixed point

The question asks for a proof that a decreasing continuous `f : R → R` has exactly one `c` with `f(c) = c`.
Formalized here: for an antitone continuous `f : ℝ → ℝ`, there is a unique `c` with `f c = c`.

Source: https://math.stackexchange.com/questions/568244
-/

namespace OMA.S_mse_568244

theorem main : ∀ f : ℝ → ℝ, Antitone f → Continuous f → ∃! c : ℝ, f c = c := by
  sorry

end OMA.S_mse_568244
