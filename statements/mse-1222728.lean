import Mathlib

/-!
# (a + b√2)^n has the form k + l√2

The question asks to prove that `(a + b√2)^n` is of the form `k + l√2` for integers `a, b, k, l` and `n > 1`.
Formalized here for integers `a b`, naturals `n > 1`, with `k, l` integers.

Source: https://math.stackexchange.com/questions/1222728
-/

namespace OMA.S_mse_1222728

theorem main : ∀ (a b : ℤ) (n : ℕ), 1 < n → ∃ k l : ℤ, ((a : ℝ) + b * Real.sqrt 2) ^ n = k + l * Real.sqrt 2 := by
  sorry

end OMA.S_mse_1222728
