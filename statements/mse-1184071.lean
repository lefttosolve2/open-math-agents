import Mathlib

/-!
# sin⁴α − cos⁴α = 2 sin²α − 1

The question: prove the identity `sin⁴α − cos⁴α = 2 sin²α − 1`. Factor `sin⁴α − cos⁴α = (sin²α − cos²α)(sin²α + cos²α) = sin²α − cos²α = 2 sin²α − 1`.

Source: https://math.stackexchange.com/questions/1184071
-/

namespace OMA.S_mse_1184071

theorem main : ∀ α : ℝ, Real.sin α ^ 4 - Real.cos α ^ 4 = 2 * Real.sin α ^ 2 - 1 := by
  sorry

end OMA.S_mse_1184071
