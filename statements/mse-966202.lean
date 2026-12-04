import Mathlib

/-!
# gcd(n^3 - 1, n + 1) = 1 for all even n

The question asks to prove that if `n` is even, then `gcd(n^3 - 1, n + 1) = 1`.
Formalized here for even integers `n`, with `Int.gcd`.

Source: https://math.stackexchange.com/questions/966202
-/

namespace OMA.S_mse_966202

theorem main : ∀ n : ℤ, Even n → Int.gcd (n ^ 3 - 1) (n + 1) = 1 := by
  sorry

end OMA.S_mse_966202
