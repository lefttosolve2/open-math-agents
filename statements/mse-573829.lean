import Mathlib

/-!
# n^3 is congruent to 0, 1 or -1 modulo 9

The question asks to show that for any `n ∈ ℤ`, `n^3` is congruent to `0`, `1` or `-1` modulo `9`.

Source: https://math.stackexchange.com/questions/573829
-/

namespace OMA.S_mse_573829

theorem main : ∀ n : ℤ, n ^ 3 ≡ 0 [ZMOD 9] ∨ n ^ 3 ≡ 1 [ZMOD 9] ∨ n ^ 3 ≡ -1 [ZMOD 9] := by
  sorry

end OMA.S_mse_573829
