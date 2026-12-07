import Mathlib

/-!
# (csc x + cot x)/(tan x + sin x) = cot x csc x

The question: prove `(csc x + cot x)/(tan x + sin x) = cot x csc x`. Stated for `sin x ≠ 0` and `cos x ≠ 0`, with `csc x = 1/sin x`; then `cos x ≠ −1`, so `tan x + sin x = sin x (1 + cos x)/cos x ≠ 0`. Both sides equal `cos x/sin²x`.

Source: https://math.stackexchange.com/questions/3019535
-/

namespace OMA.S_mse_3019535

theorem main : ∀ x : ℝ, Real.sin x ≠ 0 → Real.cos x ≠ 0 → (1 / Real.sin x + Real.cot x) / (Real.tan x + Real.sin x) = Real.cot x * (1 / Real.sin x) := by
  sorry

end OMA.S_mse_3019535
