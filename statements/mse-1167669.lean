import Mathlib

/-!
# 10^(2k+1) + 1 is never a perfect square

The question asks whether `10^(2k+1) + 1` can be a perfect square.
Formalized here: for every natural number `k`, `10 ^ (2 * k + 1) + 1` is not a square.

Source: https://math.stackexchange.com/questions/1167669
-/

namespace OMA.S_mse_1167669

theorem main : ∀ k : ℕ, ¬ IsSquare (10 ^ (2 * k + 1) + 1) := by
  sorry

end OMA.S_mse_1167669
