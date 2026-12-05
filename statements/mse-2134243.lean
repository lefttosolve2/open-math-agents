import Mathlib

/-!
# No number of the form 10...014 is divisible by 7

The question asks to show that no number of the form `10...014` is divisible by `7`. Such a number is `10^m + 14` with `m ≥ 2` (a `1`, then `m - 2` zeros, then `14`).

Source: https://math.stackexchange.com/questions/2134243
-/

namespace OMA.S_mse_2134243

theorem main : ∀ m : ℕ, 2 ≤ m → ¬ 7 ∣ 10 ^ m + 14 := by
  sorry

end OMA.S_mse_2134243
