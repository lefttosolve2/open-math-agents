import Mathlib

/-!
# C(n, k) ≤ (en/k)^k

The question: prove `C(n, k) ≤ (e·n/k)^k`. Stated for natural `n` and `k ≥ 1` (for `k = 0` the right side is the undefined `0⁰`-type expression `(en/0)^0`).

Source: https://math.stackexchange.com/questions/311329
-/

namespace OMA.S_mse_311329

theorem main : ∀ n k : ℕ, 1 ≤ k → (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  sorry

end OMA.S_mse_311329
