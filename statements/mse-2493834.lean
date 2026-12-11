import Mathlib

/-!
# a + b = 1 ⟹ (a + 1/a)³ + (b + 1/b)³ ≥ 125/4

The question asks: if `a, b` are positive real numbers such that `a + b = 1`, prove that `(a + 1/a)³ + (b + 1/b)³ ≥ 125/4`.

Source: https://math.stackexchange.com/questions/2493834
-/

namespace OMA.S_mse_2493834

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → (a + 1 / a) ^ 3 + (b + 1 / b) ^ 3 ≥ 125 / 4 := by
  sorry

end OMA.S_mse_2493834
