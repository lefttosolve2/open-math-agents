import Mathlib

/-!
# √(1 + tan x)/cot x = (1 + sin x)/cos x is not an identity

The question: prove or disprove `√(1 + tan x)/cot x = (1 + sin x)/cos x`. Disproved at `x = π/4`: the left side is `√2/1 = √2`, the right side is `(1 + √2/2)/(√2/2) = √2 + 1`.

Source: https://math.stackexchange.com/questions/1337951
-/

namespace OMA.S_mse_1337951

theorem main : ¬ ∀ x : ℝ, Real.sqrt (1 + Real.tan x) / Real.cot x = (1 + Real.sin x) / Real.cos x := by
  sorry

end OMA.S_mse_1337951
