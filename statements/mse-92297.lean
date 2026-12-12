import Mathlib

/-!
# n! is a difference of two squares for every n ≥ 4

The question: for `n > 3`, are there whole numbers `x, y` with `n! = x² − y²`? Yes. Stated with natural `x, y` (natural subtraction, here with `y < x`). Since `4 ∣ n!`, write `n! = 4k` with `k ≥ 1`; then `n! = (k + 1)² − (k − 1)²`. The factorial is written `Nat.factorial`.

Source: https://math.stackexchange.com/questions/92297
-/

namespace OMA.S_mse_92297

theorem main : ∀ n : ℕ, 4 ≤ n → ∃ x y : ℕ, Nat.factorial n = x ^ 2 - y ^ 2 := by
  sorry

end OMA.S_mse_92297
