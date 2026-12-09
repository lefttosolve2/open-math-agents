import Mathlib

/-!
# tan(x/2) sec x = tan x − tan(x/2)

The question: prove `tan(x/2) sec x = tan x − tan(x/2)`. Here `cos x ≠ 0` and `cos(x/2) ≠ 0`, so every term is defined, and `sec x` is written `(cos x)⁻¹`. With `t = x/2`, `cos 2t = 2cos²t − 1` and `sin 2t = 2 sin t cos t`; clearing denominators both sides agree.

Source: https://math.stackexchange.com/questions/3747280
-/

namespace OMA.S_mse_3747280

theorem main : ∀ x : ℝ, Real.cos x ≠ 0 → Real.cos (x / 2) ≠ 0 → Real.tan (x / 2) * (Real.cos x)⁻¹ = Real.tan x - Real.tan (x / 2) := by
  sorry

end OMA.S_mse_3747280
