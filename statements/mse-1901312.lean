import Mathlib

/-!
# (21n + 4)/(14n + 3) is irreducible for every positive integer n

The question asks to prove that for all positive integers `n`, the fraction `(21n + 4)/(14n + 3)` is irreducible.
Formalized here as `gcd(21n + 4, 14n + 3) = 1` for natural `n > 0`.

Source: https://math.stackexchange.com/questions/1901312
-/

namespace OMA.S_mse_1901312

theorem main : ∀ n : ℕ, 0 < n → Nat.gcd (21 * n + 4) (14 * n + 3) = 1 := by
  sorry

end OMA.S_mse_1901312
