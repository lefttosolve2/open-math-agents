import Mathlib

/-!
# (1 + 1/n)^n < 3

The question asks for a proof that `(1 + 1/n)^n < 3`.
Formalized here: that inequality for every positive natural number `n`.

Source: https://math.stackexchange.com/questions/4801015
-/

namespace OMA.S_mse_4801015

theorem main : ∀ n : ℕ, 0 < n → (1 + 1 / (n : ℝ)) ^ n < 3 := by
  sorry

end OMA.S_mse_4801015
