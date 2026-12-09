import Mathlib

/-!
# (1 + 1/x)(1 + 1/y) ≥ (1 + 2/(x + y))² for x, y > 0

The question asks: let `x, y ∈ ℝ⁺`; prove that `(1 + 1/x)(1 + 1/y) ≥ (1 + 2/(x + y))²`.

Source: https://math.stackexchange.com/questions/2650818
-/

namespace OMA.S_mse_2650818

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → (1 + 1 / x) * (1 + 1 / y) ≥ (1 + 2 / (x + y)) ^ 2 := by
  sorry

end OMA.S_mse_2650818
