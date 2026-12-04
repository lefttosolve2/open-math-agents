import Mathlib

/-!
# gcd(3n, 3n + 2) = 1 when n is odd

The question asks why `gcd(3n, 3n + 2) = 1` when `n` is odd.
Formalized here for odd integers `n`, with `Int.gcd`.

Source: https://math.stackexchange.com/questions/975685
-/

namespace OMA.S_mse_975685

theorem main : ∀ n : ℤ, Odd n → Int.gcd (3 * n) (3 * n + 2) = 1 := by
  sorry

end OMA.S_mse_975685
