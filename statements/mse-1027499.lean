import Mathlib

/-!
# An even number has an even count of odd digits in base 3

The question: if `(d_0, d_1, …, d_k)_3` is the ternary representation of an even integer `n`, show that an even number of the digits `d_i` are odd. Since `3 ≡ 1 (mod 2)`, `n` has the same parity as its base-`3` digit sum, which has the same parity as the count of odd digits.

Source: https://math.stackexchange.com/questions/1027499
-/

namespace OMA.S_mse_1027499

theorem main : ∀ n : ℕ, Even n → Even ((Nat.digits 3 n).countP (fun d => d % 2 = 1)) := by
  sorry

end OMA.S_mse_1027499
