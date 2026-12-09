import Mathlib

/-!
# {x ∈ ℝ : x² + eˣ = 1} is compact

The question: show that `{x ∈ ℝ : x² + eˣ = 1}` is compact. It is closed as the preimage of a point under a continuous map, and bounded because `eˣ > 0` forces `x² < 1`.

Source: https://math.stackexchange.com/questions/2291844
-/

namespace OMA.S_mse_2291844

theorem main : IsCompact {x : ℝ | x ^ 2 + Real.exp x = 1} := by
  sorry

end OMA.S_mse_2291844
