import Mathlib

/-!
# If n is not a perfect square then no rational q has q² = n

The question asks how to prove that if `n ∈ ℕ` is not a perfect square, then there is no rational `q` with `q² = n`.

Source: https://math.stackexchange.com/questions/2090097
-/

namespace OMA.S_mse_2090097

theorem main : ∀ n : ℕ, ¬ IsSquare n → ¬ ∃ q : ℚ, q ^ 2 = n := by
  sorry

end OMA.S_mse_2090097
