import Mathlib

/-!
# x^4 + y^4 + z^4 - w^4 = 1995 has no integer solutions

The question asks for all integral solutions of `x^4 + y^4 + z^4 - w^4 = 1995`. The answer: there are none. Fourth powers are `0` or `1` modulo `16`, while `1995 ≡ 11 (mod 16)`.

Source: https://math.stackexchange.com/questions/1890130
-/

namespace OMA.S_mse_1890130

theorem main : ¬ ∃ x y z w : ℤ, x ^ 4 + y ^ 4 + z ^ 4 - w ^ 4 = 1995 := by
  sorry

end OMA.S_mse_1890130
