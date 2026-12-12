import Mathlib

/-!
# 100k + 11 is never a perfect square

The question: is a number of the form `100k + 11` ever a square? No. Stated for integers `k, n`. Squares are `0` or `1` mod `4`, while `100k + 11 ≡ 3 (mod 4)`.

Source: https://math.stackexchange.com/questions/581726
-/

namespace OMA.S_mse_581726

theorem main : ∀ k n : ℤ, n ^ 2 ≠ 100 * k + 11 := by
  sorry

end OMA.S_mse_581726
