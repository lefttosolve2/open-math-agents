import Mathlib

/-!
# 1 is the only common divisor of n and n + 2 for odd n

The question asks to prove that for any odd integer `n`, `1` is the only common divisor of `n` and `n + 2`. Formalized for nonnegative divisors `d` (divisors are taken up to sign).

Source: https://math.stackexchange.com/questions/871695
-/

namespace OMA.S_mse_871695

theorem main : ∀ n : ℤ, Odd n → ∀ d : ℕ, (d : ℤ) ∣ n → (d : ℤ) ∣ n + 2 → d = 1 := by
  sorry

end OMA.S_mse_871695
