import Mathlib

/-!
# 11…1 22…2 (100 digits each) is a product of two consecutive integers

The question asks to prove that the number written with 100 ones followed by 100 twos is the product of two consecutive positive integers.
With `R = (10^100 - 1)/9` (the repunit of 100 ones) the number is `R · 10^100 + 2R`.

Source: https://math.stackexchange.com/questions/2027522
-/

namespace OMA.S_mse_2027522

theorem main : ∃ k : ℕ, 0 < k ∧ (10 ^ 100 - 1) / 9 * 10 ^ 100 + 2 * ((10 ^ 100 - 1) / 9) = k * (k + 1) := by
  sorry

end OMA.S_mse_2027522
