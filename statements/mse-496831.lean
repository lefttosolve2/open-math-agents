import Mathlib

/-!
# (3!)^n divides (3n)! for every positive integer n

The question asks to show that for any positive integer `n`, `(3n)!/(3!)^n` is an integer, i.e. `(3!)^n ∣ (3n)!`.

Source: https://math.stackexchange.com/questions/496831
-/

namespace OMA.S_mse_496831

theorem main : ∀ n : ℕ, (Nat.factorial 3) ^ n ∣ Nat.factorial (3 * n) := by
  sorry

end OMA.S_mse_496831
