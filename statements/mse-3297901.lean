import Mathlib

/-!
# Q^n is countable

The question asks whether a proof by the enumeration principle shows that `ℚⁿ` is countable for every `n`.
Formalized here: for every `n`, the type of functions `Fin n → ℚ` is countable.

Source: https://math.stackexchange.com/questions/3297901
-/

namespace OMA.S_mse_3297901

theorem main : ∀ n : ℕ, Countable (Fin n → ℚ) := by
  sorry

end OMA.S_mse_3297901
