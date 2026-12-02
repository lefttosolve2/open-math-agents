import Mathlib

/-!
# cot x + tan x = csc x sec x

The question asks for a proof of `cot x + tan x = csc x sec x`.
Formalized here: with `cot = cos/sin`, `tan = sin/cos`, `csc = 1/sin`, `sec = 1/cos`, whenever `sin x ≠ 0` and `cos x ≠ 0`.

Source: https://math.stackexchange.com/questions/2555645
-/

namespace OMA.S_mse_2555645

theorem main : ∀ x : ℝ, Real.sin x ≠ 0 → Real.cos x ≠ 0 → Real.cos x / Real.sin x + Real.sin x / Real.cos x = 1 / Real.sin x * (1 / Real.cos x) := by
  sorry

end OMA.S_mse_2555645
