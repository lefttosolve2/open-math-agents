import Mathlib

/-!
# When (2n - 7)/(5n - 23) is in lowest terms

The question asks to find all `n` such that the fraction `(2n - 7)/(5n - 23)` cannot be reduced, i.e. `gcd(2n - 7, 5n - 23) = 1`. Formalized for integers `n`; the answer is exactly the `n` with `11 ∤ 2n - 7`, since `5(2n - 7) - 2(5n - 23) = 11`.

Source: https://math.stackexchange.com/questions/1804676
-/

namespace OMA.S_mse_1804676

theorem main : ∀ n : ℤ, Int.gcd (2 * n - 7) (5 * n - 23) = 1 ↔ ¬ (11 : ℤ) ∣ 2 * n - 7 := by
  sorry

end OMA.S_mse_1804676
