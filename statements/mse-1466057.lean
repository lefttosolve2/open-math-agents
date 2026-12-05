import Mathlib

/-!
# 2^(n+1) > n^2 for every natural n

The question asks to prove `2^{n+1} > n²` for `n ∈ ℕ`.
Formalized here for every natural `n` (including `0`).

Source: https://math.stackexchange.com/questions/1466057
-/

namespace OMA.S_mse_1466057

theorem main : ∀ n : ℕ, n ^ 2 < 2 ^ (n + 1) := by
  sorry

end OMA.S_mse_1466057
