import Mathlib

/-!
# A common divisor of n² + 3 and (n+1)² + 3 is 1 or 13

The question asks to prove that the only positive integers that can divide two successive numbers of the form `n² + 3` are `1` and `13`.
Formalized here for naturals `d > 0` and `n`: if `d ∣ n² + 3` and `d ∣ (n+1)² + 3` then `d = 1` or `d = 13`.

Source: https://math.stackexchange.com/questions/1636176
-/

namespace OMA.S_mse_1636176

theorem main : ∀ d n : ℕ, 0 < d → d ∣ n ^ 2 + 3 → d ∣ (n + 1) ^ 2 + 3 → d = 1 ∨ d = 13 := by
  sorry

end OMA.S_mse_1636176
