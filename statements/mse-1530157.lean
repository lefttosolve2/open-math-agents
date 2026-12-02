import Mathlib

/-!
# Formula for a(n) = -2a(n-1) - a(n-2) with a(0) = 1, a(1) = -2

The question asks for a formula for the sequence `a(0) = 1, a(1) = -2, a(n) = -2a(n-1) - a(n-2)`, with proof.
Formalized here: any integer sequence with those initial values and recurrence satisfies `a n = (-1)^n * (n + 1)`.

Source: https://math.stackexchange.com/questions/1530157
-/

namespace OMA.S_mse_1530157

theorem main : ∀ a : ℕ → ℤ, a 0 = 1 → a 1 = -2 → (∀ n, a (n + 2) = -2 * a (n + 1) - a n) → ∀ n : ℕ, a n = (-1) ^ n * ((n : ℤ) + 1) := by
  sorry

end OMA.S_mse_1530157
