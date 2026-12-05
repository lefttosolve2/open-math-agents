import Mathlib

/-!
# If P(0) and P(1) are odd then P has no integer roots

The question asks: let `P(x)` be a polynomial with integer coefficients; if `P(0)` and `P(1)` are both odd, show that `P(x)` has no integer roots.

Source: https://math.stackexchange.com/questions/4248132
-/

namespace OMA.S_mse_4248132

theorem main : ∀ P : Polynomial ℤ, Odd (P.eval 0) → Odd (P.eval 1) → ∀ n : ℤ, P.eval n ≠ 0 := by
  sorry

end OMA.S_mse_4248132
