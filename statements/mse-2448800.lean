import Mathlib

/-!
# 100…001 is not a perfect square

The question asks to prove that a number of the form `1000…0001` cannot be a perfect square, i.e. `10^n + 1` is not a perfect square for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2448800
-/

namespace OMA.S_mse_2448800

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ IsSquare (10 ^ n + 1) := by
  sorry

end OMA.S_mse_2448800
