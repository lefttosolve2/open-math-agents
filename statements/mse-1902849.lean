import Mathlib

/-!
# If 0 < a < 1 then the infimum of a^n is 0

The question asks how to prove that `inf a^n = 0` when `0 < a < 1`.
Formalized here: for a real `a` with `0 < a < 1`, the infimum over natural numbers `n` of `a ^ n` is `0`.

Source: https://math.stackexchange.com/questions/1902849
-/

namespace OMA.S_mse_1902849

theorem main : ∀ a : ℝ, 0 < a → a < 1 → ⨅ n : ℕ, a ^ n = 0 := by
  sorry

end OMA.S_mse_1902849
