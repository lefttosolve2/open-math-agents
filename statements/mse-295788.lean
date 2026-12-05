import Mathlib

/-!
# Every integer is of the form 5a + 7b

The question asks to show that every integer can be written in the form `5a + 7b` with `a, b ∈ ℤ`.

Source: https://math.stackexchange.com/questions/295788
-/

namespace OMA.S_mse_295788

theorem main : ∀ n : ℤ, ∃ a b : ℤ, n = 5 * a + 7 * b := by
  sorry

end OMA.S_mse_295788
