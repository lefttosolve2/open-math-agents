import Mathlib

/-!
# 5(x1² + ... + x5²) ≥ (x1 + ... + x5)²

The question asks for a proof of `5(x1²+x2²+x3²+x4²+x5²) ≥ (x1+x2+x3+x4+x5)²`.
Formalized here: for real `x1, ..., x5`.

Source: https://math.stackexchange.com/questions/487297
-/

namespace OMA.S_mse_487297

theorem main : ∀ x1 x2 x3 x4 x5 : ℝ, (x1 + x2 + x3 + x4 + x5) ^ 2 ≤ 5 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2) := by
  sorry

end OMA.S_mse_487297
