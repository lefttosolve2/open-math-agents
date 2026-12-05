import Mathlib

/-!
# 18 ∣ 4ⁿ + 6n − 10 for n ≥ 1

The question asks to prove that `4ⁿ + 6n − 10` is divisible by `18` for all `n ∈ ℕ`.
Formalized here in the integers for `n ≥ 1` (the base case in the question is `n = 1`; at `n = 0` the value is `−9`, which is not divisible by `18`).

Source: https://math.stackexchange.com/questions/2495561
-/

namespace OMA.S_mse_2495561

theorem main : ∀ n : ℕ, 1 ≤ n → (18 : ℤ) ∣ 4 ^ n + 6 * n - 10 := by
  sorry

end OMA.S_mse_2495561
