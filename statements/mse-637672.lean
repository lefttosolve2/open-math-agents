import Mathlib

/-!
# (1 - cos²x)/tan x = sin x cos x

The question asks to confirm `(1 − cos²x)/tan x = sin x cos x`.
Formalized here: for real `x` with `sin x ≠ 0` and `cos x ≠ 0`, that identity.

Source: https://math.stackexchange.com/questions/637672
-/

namespace OMA.S_mse_637672

theorem main : ∀ x : ℝ, Real.sin x ≠ 0 → Real.cos x ≠ 0 → (1 - Real.cos x ^ 2) / Real.tan x = Real.sin x * Real.cos x := by
  sorry

end OMA.S_mse_637672
