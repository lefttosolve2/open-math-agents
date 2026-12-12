import Mathlib

/-!
# An upper bound for the series of 1/(2^n + n)

The question asks for an upper bound for `∑_{n ≥ 1} 1 / (2ⁿ + n)`.
Formalized here as the bound `1` (comparison with `∑ 1/2ⁿ`), with the sum indexed from `n = 0` and `n + 1` in place of `n`.

Source: https://math.stackexchange.com/questions/1569298
-/

namespace OMA.S_mse_1569298

theorem main : ∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + ((n : ℝ) + 1)) ≤ 1 := by
  sorry

end OMA.S_mse_1569298
