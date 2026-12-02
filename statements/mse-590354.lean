import Mathlib

/-!
# 2^500 + 15 and 2^500 + 16 are not both squares

The question asks how to prove that either `2^500 + 15` or `2^500 + 16` is not a perfect square.
Formalized here: at least one of `2 ^ 500 + 15` and `2 ^ 500 + 16` is not a square in `ℕ`.

Source: https://math.stackexchange.com/questions/590354
-/

namespace OMA.S_mse_590354

theorem main : ¬ IsSquare (2 ^ 500 + 15 : ℕ) ∨ ¬ IsSquare (2 ^ 500 + 16 : ℕ) := by
  sorry

end OMA.S_mse_590354
