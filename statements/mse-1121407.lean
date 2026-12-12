import Mathlib

/-!
# n^4 + 4 is not prime for n ≥ 2

The question asks to show that for all `n ∈ ℕ` with `n ≥ 2`, `n^4 + 4` is not a prime number. The proof uses `n^4 + 4 = (n^2 + 2n + 2)((n - 1)^2 + 1)`.

Source: https://math.stackexchange.com/questions/1121407
-/

namespace OMA.S_mse_1121407

theorem main : ∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime (n ^ 4 + 4) := by
  sorry

end OMA.S_mse_1121407
