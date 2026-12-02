import Mathlib

/-!
# Polynomial growth against geometric decay

The question asks whether x^a b^x tends to 0 as x → ∞ for every real a when b ∈ [0, 1).
Formalized here: for all real a and b with 0 ≤ b < 1, the function x ↦ x^a b^x (real powers) tends to 0 as x → +∞.

Source: https://math.stackexchange.com/questions/65390
-/

namespace OMA.S_mse_65390

theorem main : ∀ a b : ℝ, 0 ≤ b → b < 1 →
    Filter.Tendsto (fun x : ℝ => x ^ a * b ^ x) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_65390
