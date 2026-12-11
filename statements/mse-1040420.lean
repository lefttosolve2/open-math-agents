import Mathlib

/-!
# n^3 > (n+1)^2 for n > 2

The question asks whether an induction proof of `n³ > (n+1)²` for `n > 2` is correct.
Formalized here: for every natural `n > 2`, `(n + 1) ^ 2 < n ^ 3`.

Source: https://math.stackexchange.com/questions/1040420
-/

namespace OMA.S_mse_1040420

theorem main : ∀ n : ℕ, 2 < n → (n + 1) ^ 2 < n ^ 3 := by
  sorry

end OMA.S_mse_1040420
