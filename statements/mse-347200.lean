import Mathlib

/-!
# Σ_{n ≥ 1} 1/(n kⁿ) = log(k/(k − 1)) for k > 1

The question: evaluate `Σ_{n=1}^∞ 1/(n kⁿ)` for `k > 1` (the asker expects `log 2` at `k = 2`). The sum is `log(k/(k − 1))`; the statement indexes from `0` with `n ↦ n + 1`. It is `−log(1 − x) = Σ xⁿ⁺¹/(n + 1)` at `x = 1/k`.

Source: https://math.stackexchange.com/questions/347200
-/

namespace OMA.S_mse_347200

theorem main : ∀ k : ℝ, 1 < k → HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * k ^ (n + 1))) (Real.log (k / (k - 1))) := by
  sorry

end OMA.S_mse_347200
