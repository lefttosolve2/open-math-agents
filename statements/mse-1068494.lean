import Mathlib

/-!
# C(n,2) + C(n-1,2) is a perfect square

The question asks to prove that for a positive integer `n > 1`, `C(n,2) + C(n-1,2)` is always a perfect square.

Source: https://math.stackexchange.com/questions/1068494
-/

namespace OMA.S_mse_1068494

theorem main : ∀ n : ℕ, 1 < n → IsSquare (n.choose 2 + (n - 1).choose 2) := by
  sorry

end OMA.S_mse_1068494
