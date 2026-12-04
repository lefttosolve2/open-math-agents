import Mathlib

/-!
# Every n >= 12 is a sum of 4s and 5s

The question asks to prove that each integer `n ≥ 12` is a sum of 4's and 5's.
Formalized here as: for natural `n ≥ 12` there are natural `a, b` with `4a + 5b = n`.

Source: https://math.stackexchange.com/questions/3113510
-/

namespace OMA.S_mse_3113510

theorem main : ∀ n : ℕ, 12 ≤ n → ∃ a b : ℕ, 4 * a + 5 * b = n := by
  sorry

end OMA.S_mse_3113510
