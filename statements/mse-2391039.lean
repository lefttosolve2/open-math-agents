import Mathlib

/-!
# n! + 5 is never a perfect square

The question asks to prove that `n! + 5` is not a perfect square for `n ∈ ℕ`. For `n ≥ 3`, `n! + 5 ≡ 2 (mod 3)`; the values `6, 6, 7` for `n = 0, 1, 2` are not squares.

Source: https://math.stackexchange.com/questions/2391039
-/

namespace OMA.S_mse_2391039

theorem main : ∀ n : ℕ, ¬ IsSquare (Nat.factorial n + 5) := by
  sorry

end OMA.S_mse_2391039
