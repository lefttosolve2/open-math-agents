import Mathlib

/-!
# n! > n³ for n > 5

The question asks to prove `n! > n³` for `n > 5`.

Source: https://math.stackexchange.com/questions/49700
-/

namespace OMA.S_mse_49700

theorem main : ∀ n : ℕ, 5 < n → n ^ 3 < Nat.factorial n := by
  sorry

end OMA.S_mse_49700
