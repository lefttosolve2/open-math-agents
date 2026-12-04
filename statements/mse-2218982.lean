import Mathlib

/-!
# The positive n whose quotient and remainder on division by 11 agree

The question asks how many positive integers `n` have quotient equal to remainder when divided by `11`.
There are `10`: exactly the multiples `12r` for `r = 1, …, 10`. Formalized here as the full solution set over `ℕ`.

Source: https://math.stackexchange.com/questions/2218982
-/

namespace OMA.S_mse_2218982

theorem main : {n : ℕ | 0 < n ∧ n / 11 = n % 11} = {12, 24, 36, 48, 60, 72, 84, 96, 108, 120} := by
  sorry

end OMA.S_mse_2218982
