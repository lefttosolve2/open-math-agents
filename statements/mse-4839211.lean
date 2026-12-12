import Mathlib

/-!
# a^2 + b^2 ≡ 3 mod 4 has no integer solutions

The question asks how to show that `a² + b² ≡ 3 (mod 4)` has no integer solutions.
Formalized here: for all integers `a b`, `¬ (a ^ 2 + b ^ 2 ≡ 3 [ZMOD 4])`.

Source: https://math.stackexchange.com/questions/4839211
-/

namespace OMA.S_mse_4839211

theorem main : ∀ a b : ℤ, ¬ (a ^ 2 + b ^ 2 ≡ 3 [ZMOD 4]) := by
  sorry

end OMA.S_mse_4839211
