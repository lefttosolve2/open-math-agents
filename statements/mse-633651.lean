import Mathlib

/-!
# If 3n + 1 is a perfect square then n + 1 is a sum of three squares

The question asks: if `n > 1` is an integer such that `3n + 1` is a perfect square, show that `n + 1` is the sum of three perfect squares.
Formalized here over ℕ.

Source: https://math.stackexchange.com/questions/633651
-/

namespace OMA.S_mse_633651

theorem main : ∀ n : ℕ, 1 < n → (∃ k : ℕ, 3 * n + 1 = k ^ 2) → ∃ a b c : ℕ, n + 1 = a ^ 2 + b ^ 2 + c ^ 2 := by
  sorry

end OMA.S_mse_633651
