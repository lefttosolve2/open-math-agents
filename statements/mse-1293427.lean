import Mathlib

/-!
# 1/n = 1/(n+1) + 1/(n(n+1)) for integers n

The question asks to prove `1/n = 1/(n+1) + 1/(n(n+1))` for all integers `n`.
Formalized here in `ℚ` for integers `n` with `n ≠ 0` and `n ≠ -1`, where both sides are defined.

Source: https://math.stackexchange.com/questions/1293427
-/

namespace OMA.S_mse_1293427

theorem main : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → (1 : ℚ) / n = 1 / (n + 1) + 1 / (n * (n + 1)) := by
  sorry

end OMA.S_mse_1293427
