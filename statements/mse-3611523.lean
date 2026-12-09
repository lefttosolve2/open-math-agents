import Mathlib

/-!
# A cubic with integer coefficients and p(0), p(1) odd has no integer root

The question: `p(x) = ax³ + bx² + cx + d` has integer coefficients and `p(0)`, `p(1)` odd; show `p` has no integer root. For even `x`, `p(x) ≡ d`; for odd `x`, `p(x) ≡ a + b + c + d (mod 2)`. Both are odd.

Source: https://math.stackexchange.com/questions/3611523
-/

namespace OMA.S_mse_3611523

theorem main : ∀ a b c d : ℤ, Odd d → Odd (a + b + c + d) → ∀ x : ℤ, a * x ^ 3 + b * x ^ 2 + c * x + d ≠ 0 := by
  sorry

end OMA.S_mse_3611523
