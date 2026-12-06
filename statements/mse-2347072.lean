import Mathlib

/-!
# n = a² + 3b² has an integer solution iff n = x² + xy + y² does

The question: for a natural number `n`, prove `a² + 3b² = n` has integer solutions if and only if `x² + xy + y² = n` does. Stated for every integer `n`. Forward: `x = a − b`, `y = 2b`. Backward: one of `x`, `y`, `x + y` is even; if `y = 2m` take `a = x + m`, `b = m`; if `x = 2k` take `a = y + k`, `b = k`; if `x + y = 2b` take `a = x − b`.

Source: https://math.stackexchange.com/questions/2347072
-/

namespace OMA.S_mse_2347072

theorem main : ∀ n : ℤ, (∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = n) ↔ (∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = n) := by
  sorry

end OMA.S_mse_2347072
