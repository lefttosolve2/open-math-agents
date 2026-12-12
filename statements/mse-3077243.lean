import Mathlib

/-!
# 2^(3n) · 3^n divides (4n)!

The question asks to prove that for any positive integer `n`, `(4n)!` is divisible by `2^(3n) · 3^n`. Shown for every natural `n`.

Source: https://math.stackexchange.com/questions/3077243
-/

namespace OMA.S_mse_3077243

theorem main : ∀ n : ℕ, 2 ^ (3 * n) * 3 ^ n ∣ Nat.factorial (4 * n) := by
  sorry

end OMA.S_mse_3077243
