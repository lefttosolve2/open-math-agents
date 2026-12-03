import Mathlib

/-!
# 2(n+1) <= (n+2)^2

The question asks for an induction proof of `2(n+1) ≤ (n+2)^2`.
Formalized here: that inequality for every natural `n`.

Source: https://math.stackexchange.com/questions/3894498
-/

namespace OMA.S_mse_3894498

theorem main : ∀ n : ℕ, 2 * (n + 1) ≤ (n + 2) ^ 2 := by
  sorry

end OMA.S_mse_3894498
