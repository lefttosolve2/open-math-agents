import Mathlib

/-!
# 294x + 266y = 28 has infinitely many integer solutions

The question: how many integer solutions `(x, y)` does `294x + 266y = 28` have? Since `gcd(294, 266) = 14` divides `28`, there are infinitely many: `(−18 + 19t, 20 − 21t)` is a solution for every integer `t`.

Source: https://math.stackexchange.com/questions/2387596
-/

namespace OMA.S_mse_2387596

theorem main : Set.Infinite {p : ℤ × ℤ | 294 * p.1 + 266 * p.2 = 28} := by
  sorry

end OMA.S_mse_2387596
