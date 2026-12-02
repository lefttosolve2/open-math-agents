import Mathlib

/-!
# If n divides m then n divides m^2

The question asks for a proof that if `n ∣ m` then `n ∣ m²`.
Formalized here: `∀ n m : ℕ, n ∣ m → n ∣ m ^ 2`.

Source: https://math.stackexchange.com/questions/1466848
-/

namespace OMA.S_mse_1466848

theorem main : ∀ n m : ℕ, n ∣ m → n ∣ m ^ 2 := by
  sorry

end OMA.S_mse_1466848
