import Mathlib

/-!
# Every odd integer has the form 2k + 5 and every even integer has the form 2k + 6

The question asks to prove that every odd number is of the form `2k + 5`, and whether every even number is of the form `2k + 6`, with `k` an integer.
Formalized here for integers: both hold.

Source: https://math.stackexchange.com/questions/2417174
-/

namespace OMA.S_mse_2417174

theorem main : (∀ n : ℤ, Odd n → ∃ k : ℤ, n = 2 * k + 5) ∧ (∀ n : ℤ, Even n → ∃ k : ℤ, n = 2 * k + 6) := by
  sorry

end OMA.S_mse_2417174
