import Mathlib

/-!
# n^2 > 7n + 1 for n >= 8

The question asks to prove that `n^2 > 7n + 1` for all `n ≥ 8`.
Formalized here for natural `n ≥ 8`.

Source: https://math.stackexchange.com/questions/2651958
-/

namespace OMA.S_mse_2651958

theorem main : ∀ n : ℕ, 8 ≤ n → 7 * n + 1 < n ^ 2 := by
  sorry

end OMA.S_mse_2651958
