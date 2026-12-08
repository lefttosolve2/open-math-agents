import Mathlib

/-!
# The power of 2 whose last five digits are all 3s or 6s ends in 66336

The question (olympiad): there is a power of `2` whose last five decimal digits are all `3`s or `6`s; find those five digits. Stated as: such a power exists, and every such power ends in `66336`. The digit in place `10ⁱ` of `2ⁿ` is `2ⁿ / 10ⁱ % 10`. For `n ≥ 5`, `32` divides `2ⁿ` and `10⁵`, so it divides the last five digits, and among the 32 strings of `3`s and `6`s only `66336` is a multiple of `32`; for `n < 5` the fifth digit is `0`. `2¹¹⁹⁶` is a witness.

Source: https://math.stackexchange.com/questions/630881
-/

namespace OMA.S_mse_630881

theorem main : (∃ n : ℕ, ∀ i < 5, 2 ^ n / 10 ^ i % 10 = 3 ∨ 2 ^ n / 10 ^ i % 10 = 6) ∧ ∀ n : ℕ, (∀ i < 5, 2 ^ n / 10 ^ i % 10 = 3 ∨ 2 ^ n / 10 ^ i % 10 = 6) → 2 ^ n % 100000 = 66336 := by
  sorry

end OMA.S_mse_630881
