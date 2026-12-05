import Mathlib

/-!
# (1 + 1/n)^n < n for every natural n >= 3

The question asks to prove that for each natural number `n ≥ 3`, `(1 + 1/n)ⁿ < n`.
Formalized here over `ℝ` for every `n : ℕ` with `n ≥ 3`.

Source: https://math.stackexchange.com/questions/582459
-/

namespace OMA.S_mse_582459

theorem main : ∀ n : ℕ, 3 ≤ n → (1 + 1 / (n : ℝ)) ^ n < n := by
  sorry

end OMA.S_mse_582459
