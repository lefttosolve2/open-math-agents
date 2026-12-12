import Mathlib

/-!
# k^8 >= (k^2 - 1)^4 for k >= 1

The question asks to prove `k^8 ≥ (k^2 - 1)^4` for `k ≥ 1`.
Formalized here for real `k ≥ 1`.

Source: https://math.stackexchange.com/questions/2268309
-/

namespace OMA.S_mse_2268309

theorem main : ∀ k : ℝ, 1 ≤ k → (k ^ 2 - 1) ^ 4 ≤ k ^ 8 := by
  sorry

end OMA.S_mse_2268309
