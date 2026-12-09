import Mathlib

/-!
# 4ˣ + 9ˣ + 25ˣ = 6ˣ + 10ˣ + 15ˣ only at x = 0

The question: show without derivatives that `0` is the only real solution of `4ˣ + 9ˣ + 25ˣ = 6ˣ + 10ˣ + 15ˣ`. With `a = 2ˣ`, `b = 3ˣ`, `c = 5ˣ` the equation reads `a² + b² + c² = ab + bc + ca`, that is `(a − b)² + (b − c)² + (c − a)² = 0`, so `2ˣ = 3ˣ`, which holds only at `x = 0`.

Source: https://math.stackexchange.com/questions/2398436
-/

namespace OMA.S_mse_2398436

theorem main : ∀ x : ℝ, (4 : ℝ) ^ x + (9 : ℝ) ^ x + (25 : ℝ) ^ x = (6 : ℝ) ^ x + (10 : ℝ) ^ x + (15 : ℝ) ^ x ↔ x = 0 := by
  sorry

end OMA.S_mse_2398436
