import Mathlib

/-!
# 2^n + 1 is never a perfect cube

The question asks to prove that `2ⁿ + 1` is never a perfect cube.
Formalized here for natural `n` and natural `k` (a cube equal to the positive number `2ⁿ + 1` has a positive root).

Source: https://math.stackexchange.com/questions/947306
-/

namespace OMA.S_mse_947306

theorem main : ∀ n k : ℕ, 2 ^ n + 1 ≠ k ^ 3 := by
  sorry

end OMA.S_mse_947306
