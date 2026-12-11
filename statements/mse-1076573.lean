import Mathlib

/-!
# A square cannot end in four equal nonzero digits

The question asks for a proof that the square of a positive integer cannot end with four equal digits
different from `0`. Formalized here: the last four digits `dddd` with `d` from `1` to `9`.

Source: https://math.stackexchange.com/questions/1076573
-/

namespace OMA.S_mse_1076573

theorem main : ∀ n d : ℕ, 0 < n → 1 ≤ d → d ≤ 9 → n ^ 2 % 10000 ≠ 1111 * d := by
  sorry

end OMA.S_mse_1076573
