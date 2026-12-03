import Mathlib

/-!
# A product of integers is zero only if a factor is zero

The question asks for an induction proof that if `a_1 ⋯ a_n = 0` for integers then some `a_i = 0`.
Formalized here: for `a : Fin n → ℤ` with `∏ i, a i = 0`, there is `i` with `a i = 0`.

Source: https://math.stackexchange.com/questions/4542322
-/

namespace OMA.S_mse_4542322

theorem main : ∀ (n : ℕ) (a : Fin n → ℤ), ∏ i, a i = 0 → ∃ i, a i = 0 := by
  sorry

end OMA.S_mse_4542322
