import Mathlib

/-!
# Every integer greater than 11 is a sum of two composite numbers

The question asks to prove that every integer greater than `11` is the sum of two composite numbers. Formalized for natural `n > 11`, with composite meaning greater than `1` and not prime. Even `n` is `4 + (n - 4)`, odd `n` is `9 + (n - 9)`.

Source: https://math.stackexchange.com/questions/450930
-/

namespace OMA.S_mse_450930

theorem main : ∀ n : ℕ, 11 < n → ∃ a b : ℕ, 1 < a ∧ ¬ a.Prime ∧ 1 < b ∧ ¬ b.Prime ∧ n = a + b := by
  sorry

end OMA.S_mse_450930
