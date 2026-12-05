import Mathlib

/-!
# No integer of the form 8k + 7 is a sum of three squares

The question asks to show that an integer of the form `8k + 7` cannot be written as the sum of three squares. Formalized for integers `a, b, c, k`; squares are `0, 1, 4` modulo `8`.

Source: https://math.stackexchange.com/questions/779784
-/

namespace OMA.S_mse_779784

theorem main : ¬ ∃ a b c k : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 8 * k + 7 := by
  sorry

end OMA.S_mse_779784
