import Mathlib

/-!
# 2ⁿ + 1 is a perfect square only for n = 3

The question: find all natural numbers `n` for which `2ⁿ + 1` is a perfect square. Only `n = 3`. If `2ⁿ + 1 = m²` then `(m − 1)(m + 1) = 2ⁿ`, so `m − 1` and `m + 1` are powers of `2` differing by `2`, which forces `m − 1 = 2`.

Source: https://math.stackexchange.com/questions/955907
-/

namespace OMA.S_mse_955907

theorem main : ∀ n : ℕ, (∃ m : ℕ, 2 ^ n + 1 = m ^ 2) ↔ n = 3 := by
  sorry

end OMA.S_mse_955907
