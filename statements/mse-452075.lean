import Mathlib

/-!
# 2ⁿ − 1 and 2ⁿ + 1 are not both prime for n ≠ 2

The question: prove that `2ⁿ − 1` and `2ⁿ + 1` cannot both be prime when `n ≠ 2`. Stated for natural `n` (natural subtraction). For `n ≥ 3`, `3 ∤ 2ⁿ`, so `3` divides `2ⁿ − 1` or `2ⁿ + 1`, and both exceed `3`; for `n = 0, 1`, `2ⁿ − 1` is `0` or `1`.

Source: https://math.stackexchange.com/questions/452075
-/

namespace OMA.S_mse_452075

theorem main : ∀ n : ℕ, n ≠ 2 → ¬ ((2 ^ n - 1).Prime ∧ (2 ^ n + 1).Prime) := by
  sorry

end OMA.S_mse_452075
