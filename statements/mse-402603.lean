import Mathlib

/-!
# For n > 2, 2^n - 1 and 2^n + 1 are not both prime

The question asks to prove that at least one of `2^n - 1` and `2^n + 1` is composite for all `n > 2`.
Formalized here as: for natural `n > 2`, they are not both prime.

Source: https://math.stackexchange.com/questions/402603
-/

namespace OMA.S_mse_402603

theorem main : ∀ n : ℕ, 2 < n → ¬ (Nat.Prime (2 ^ n - 1) ∧ Nat.Prime (2 ^ n + 1)) := by
  sorry

end OMA.S_mse_402603
