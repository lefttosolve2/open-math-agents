import Mathlib

/-!
# mⁿ ends in the same digit as m for all n ≥ 1 exactly when m ends in 0, 1, 5 or 6

The question: why are `5` and `6` (and numbers ending in them) the only numbers other than those ending in `0` and `1` whose powers all keep the same last digit? Stated as: `mⁿ ≡ m (mod 10)` for every `n ≥ 1` iff the last digit of `m` is `0, 1, 5` or `6`. The case `n = 2` rules out the other six digits (`d² ≢ d`), and for these four `d² ≡ d`, so induction gives all powers.

Source: https://math.stackexchange.com/questions/404161
-/

namespace OMA.S_mse_404161

theorem main : ∀ m : ℕ, (∀ n : ℕ, 1 ≤ n → m ^ n % 10 = m % 10) ↔ (m % 10 = 0 ∨ m % 10 = 1 ∨ m % 10 = 5 ∨ m % 10 = 6) := by
  sorry

end OMA.S_mse_404161
