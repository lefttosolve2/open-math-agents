import Mathlib

/-!
# (10^n + 3·4^n + 5)/9 is an integer

The question asks to show that `(10ⁿ + 3·4ⁿ + 5)/9` is an integer for all `n ≥ 1`.
Formalized here as `9 ∣ 10ⁿ + 3·4ⁿ + 5`.

Source: https://math.stackexchange.com/questions/120649
-/

namespace OMA.S_mse_120649

theorem main : ∀ n : ℕ, 1 ≤ n → 9 ∣ 10 ^ n + 3 * 4 ^ n + 5 := by
  sorry

end OMA.S_mse_120649
