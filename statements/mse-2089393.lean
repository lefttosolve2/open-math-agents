import Mathlib

/-!
# gcd(m + 1, n + 1) ∣ mn − 1

The question asks to prove that `gcd(m + 1, n + 1)` divides `mn − 1` for all integers `m`, `n`.

Source: https://math.stackexchange.com/questions/2089393
-/

namespace OMA.S_mse_2089393

theorem main : ∀ m n : ℤ, (Int.gcd (m + 1) (n + 1) : ℤ) ∣ m * n - 1 := by
  sorry

end OMA.S_mse_2089393
