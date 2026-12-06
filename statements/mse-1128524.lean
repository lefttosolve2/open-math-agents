import Mathlib

/-!
# 1 + mn ≤ (1 + m)ⁿ for all m, n ≥ 0

The question: use induction to prove `1 + mn ≤ (1 + m)ⁿ` for all integers `m, n ≥ 0`. Stated for natural numbers. Induct on `n`: `(1 + m)ⁿ⁺¹ ≥ (1 + mn)(1 + m) = 1 + m(n + 1) + m²n ≥ 1 + m(n + 1)`.

Source: https://math.stackexchange.com/questions/1128524
-/

namespace OMA.S_mse_1128524

theorem main : ∀ m n : ℕ, 1 + m * n ≤ (1 + m) ^ n := by
  sorry

end OMA.S_mse_1128524
