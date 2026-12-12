import Mathlib

/-!
# 20 divides 4^(2n) + 4 for n ≥ 1

The question asks to prove by induction that `20 ∣ 4^(2n) + 4` for all `n ∈ ℕ`, with the base case `n = 1` (so `ℕ` starts at `1`; for `n = 0` the value is `5`).

Source: https://math.stackexchange.com/questions/1175361
-/

namespace OMA.S_mse_1175361

theorem main : ∀ n : ℕ, 1 ≤ n → 20 ∣ 4 ^ (2 * n) + 4 := by
  sorry

end OMA.S_mse_1175361
