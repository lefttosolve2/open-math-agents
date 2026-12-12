import Mathlib

/-!
# 2000 divides 121^n - 25^n + 1900^n - (-4)^n

The question (BMO Round 1, 2000) asks to show that `121^n - 25^n + 1900^n - (-4)^n` is divisible by `2000` for any natural `n`. Since `2000 = 16 · 125`, the expression is checked modulo `16` and modulo `125`.

Source: https://math.stackexchange.com/questions/225569
-/

namespace OMA.S_mse_225569

theorem main : ∀ n : ℕ, (2000 : ℤ) ∣ 121 ^ n - 25 ^ n + 1900 ^ n - (-4) ^ n := by
  sorry

end OMA.S_mse_225569
