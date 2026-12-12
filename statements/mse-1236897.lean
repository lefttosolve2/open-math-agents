import Mathlib

/-!
# 2n + 1 and 4n^2 + 1 are relatively prime

The question asks to show that the numbers `2n + 1` and `4n^2 + 1` are relatively prime.
Formalized here for natural `n`, with `Nat.Coprime`.

Source: https://math.stackexchange.com/questions/1236897
-/

namespace OMA.S_mse_1236897

theorem main : ∀ n : ℕ, Nat.Coprime (2 * n + 1) (4 * n ^ 2 + 1) := by
  sorry

end OMA.S_mse_1236897
