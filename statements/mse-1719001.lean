import Mathlib

/-!
# x² + 1 is not a perfect square for any positive integer x

The question asks to prove that `x² + 1` cannot be a perfect square for any positive integer `x`.

Source: https://math.stackexchange.com/questions/1719001
-/

namespace OMA.S_mse_1719001

theorem main : ∀ x : ℕ, 0 < x → ¬ ∃ k : ℕ, x ^ 2 + 1 = k ^ 2 := by
  sorry

end OMA.S_mse_1719001
