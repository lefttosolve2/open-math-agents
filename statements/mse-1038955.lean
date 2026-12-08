import Mathlib

/-!
# Σ_{n ≥ 1} 2ⁿ/(1 + 2^(2ⁿ)) = 2/3

The question: evaluate `Σ_{n=1}^∞ 2ⁿ/(1 + 2^(2ⁿ))`. The sum is `2/3`; the statement indexes the series from `0` with `n ↦ n + 1`. With `g(n) = 2ⁿ/(2^(2ⁿ) − 1)`, each term is `g(n) − g(n + 1)` (since `2^(2ⁿ⁺¹) − 1 = (2^(2ⁿ) − 1)(2^(2ⁿ) + 1)`), `g(1) = 2/3`, and `0 ≤ g(n) ≤ (2/3)ⁿ`.

Source: https://math.stackexchange.com/questions/1038955
-/

namespace OMA.S_mse_1038955

theorem main : HasSum (fun n : ℕ => (2 : ℝ) ^ (n + 1) / (1 + 2 ^ (2 ^ (n + 1)))) (2 / 3) := by
  sorry

end OMA.S_mse_1038955
