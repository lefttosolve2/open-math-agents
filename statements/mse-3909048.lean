import Mathlib

/-!
# (n+1)^z − n^z ≥ n^(z−1)·(z − 1) for n, z > 0

The question: show that `(n + 1)^z − n^z ≥ n^(z−1)·(z − 1)` for all real `n, z > 0` (real powers).

Source: https://math.stackexchange.com/questions/3909048
-/

namespace OMA.S_mse_3909048

theorem main : ∀ n z : ℝ, 0 < n → 0 < z → (n + 1) ^ z - n ^ z ≥ n ^ (z - 1) * (z - 1) := by
  sorry

end OMA.S_mse_3909048
