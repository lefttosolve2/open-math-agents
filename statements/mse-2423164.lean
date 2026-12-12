import Mathlib

/-!
# If abc = 1 and a ≤ b ≤ c are positive then (a + 1)(c + 1) > 3

The question asks: for positive real numbers `a`, `b`, `c` with `abc = 1` and `a ≤ b ≤ c`, prove that `(a + 1)(c + 1) > 3`.

Source: https://math.stackexchange.com/questions/2423164
-/

namespace OMA.S_mse_2423164

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c = 1 → a ≤ b → b ≤ c → (a + 1) * (c + 1) > 3 := by
  sorry

end OMA.S_mse_2423164
