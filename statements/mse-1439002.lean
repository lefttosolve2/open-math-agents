import Mathlib

/-!
# 3 divides n³ − 4n

The question asks to prove that `n³ − 4n` is divisible by `3` for every positive integer `n`.
Formalized here over the integers with `0 < n`.

Source: https://math.stackexchange.com/questions/1439002
-/

namespace OMA.S_mse_1439002

theorem main : ∀ n : ℤ, 0 < n → 3 ∣ n ^ 3 - 4 * n := by
  sorry

end OMA.S_mse_1439002
