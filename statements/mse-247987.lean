import Mathlib

/-!
# 2^k > k^3 for k ≥ 10

The question asks: to prove `2^k > k³` for all `k ≥ 10`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/247987
-/

namespace OMA.S_mse_247987

theorem main : ∀ k : ℕ, 10 ≤ k → k ^ 3 < 2 ^ k := by
  sorry

end OMA.S_mse_247987
