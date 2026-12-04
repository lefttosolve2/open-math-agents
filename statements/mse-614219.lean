import Mathlib

/-!
# 9 divides 4^n + 6n - 1

The question asks for an inductive proof that `9 ∣ 4^n + 6n - 1` for all `n ∈ ℕ`.
Formalized here for natural `n`, with `-` in `ℕ` (`4^n ≥ 1`, so nothing truncates).

Source: https://math.stackexchange.com/questions/614219
-/

namespace OMA.S_mse_614219

theorem main : ∀ n : ℕ, 9 ∣ 4 ^ n + 6 * n - 1 := by
  sorry

end OMA.S_mse_614219
