import Mathlib

/-!
# r + 1/r an integer implies r^n + 1/r^n an integer

The question asks for an induction proof that if `r > 0` and `r + 1/r` is an integer then
`r^n + 1/r^n` is an integer for all natural `n`.
Formalized here: that statement.

Source: https://math.stackexchange.com/questions/768072
-/

namespace OMA.S_mse_768072

theorem main : ∀ r : ℝ, 0 < r → (∃ m : ℤ, r + 1 / r = m) → ∀ n : ℕ, ∃ k : ℤ, r ^ n + 1 / r ^ n = k := by
  sorry

end OMA.S_mse_768072
