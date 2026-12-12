import Mathlib

/-!
# (n+1)^n < n^(n+1) for n >= 3

The question asks to show that `(n+1)^n < n^{n+1}` for all `n ≥ 3`.
Formalized here for natural `n ≥ 3`.

Source: https://math.stackexchange.com/questions/1612256
-/

namespace OMA.S_mse_1612256

theorem main : ∀ n : ℕ, 3 ≤ n → (n + 1) ^ n < n ^ (n + 1) := by
  sorry

end OMA.S_mse_1612256
