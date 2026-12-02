import Mathlib

/-!
# sin(1/n) < 1/n

The question asks for a proof that `sin(1/n) < 1/n` for all natural numbers `n`.
Formalized here: that inequality for every positive natural number `n`.

Source: https://math.stackexchange.com/questions/368552
-/

namespace OMA.S_mse_368552

theorem main : ∀ n : ℕ, 0 < n → Real.sin (1 / (n : ℝ)) < 1 / (n : ℝ) := by
  sorry

end OMA.S_mse_368552
