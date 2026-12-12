import Mathlib

/-!
# If n is a sum of three positive squares then so is n²

The question asks: if `n = a² + b² + c²` for positive integers `a`, `b`, `c`, show that there exist positive integers `x`, `y`, `z` such that `n² = x² + y² + z²`.
Formalized here with `a`, `b`, `c`, `x`, `y`, `z` positive integers in `ℤ`.

Source: https://math.stackexchange.com/questions/1730327
-/

namespace OMA.S_mse_1730327

theorem main : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  sorry

end OMA.S_mse_1730327
