import Mathlib

/-!
# n^2 > n + 1 for n >= 2

The question asks for an induction proof that `n² > n + 1` for all `n ≥ 2`.
Formalized here: for every natural `n ≥ 2`, `n + 1 < n ^ 2`.

Source: https://math.stackexchange.com/questions/1292517
-/

namespace OMA.S_mse_1292517

theorem main : ∀ n : ℕ, 2 ≤ n → n + 1 < n ^ 2 := by
  sorry

end OMA.S_mse_1292517
