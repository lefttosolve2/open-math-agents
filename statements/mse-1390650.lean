import Mathlib

/-!
# 5^31 · 13^25 is a sum of two squares

The question asks to prove that `5^31 · 13^25` can be written as `a^2 + b^2` with `a, b ∈ ℤ`. Since `5^31 · 13^25 = 65 · c^2` with `c = 5^15 · 13^12` and `65 = 1^2 + 8^2`, one can take `a = c`, `b = 8c`.

Source: https://math.stackexchange.com/questions/1390650
-/

namespace OMA.S_mse_1390650

theorem main : ∃ a b : ℤ, (5 : ℤ) ^ 31 * 13 ^ 25 = a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_1390650
