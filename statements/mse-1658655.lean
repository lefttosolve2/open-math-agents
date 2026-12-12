import Mathlib

/-!
# Two consecutive odd integers are relatively prime

The question asks for a proof that any two consecutive odd integers `2k+1` and `2k+3` are relatively prime.
Formalized here: for every integer `k`, `Int.gcd (2 * k + 1) (2 * k + 3) = 1`.

Source: https://math.stackexchange.com/questions/1658655
-/

namespace OMA.S_mse_1658655

theorem main : ∀ k : ℤ, Int.gcd (2 * k + 1) (2 * k + 3) = 1 := by
  sorry

end OMA.S_mse_1658655
