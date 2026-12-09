import Mathlib

/-!
# ∛(18 + 5√13) + ∛(18 − 5√13) = 3

The question: show `∛(18 + 5√13) + ∛(18 − 5√13) = 3`. The cube roots are the real cube roots: here `a` and `b` are any reals with `a³ = 18 + 5√13` and `b³ = 18 − 5√13` (each is unique, since `t ↦ t³` is injective on `ℝ`; note `18 − 5√13 < 0`). Then `(ab)³ = 18² − 25·13 = −1`, so `ab = −1`, and `s = a + b` satisfies `s³ = 36 − 3s`, i.e. `(s − 3)(s² + 3s + 12) = 0`, so `s = 3`.

Source: https://math.stackexchange.com/questions/2441942
-/

namespace OMA.S_mse_2441942

theorem main : ∀ a b : ℝ, a ^ 3 = 18 + 5 * Real.sqrt 13 → b ^ 3 = 18 - 5 * Real.sqrt 13 → a + b = 3 := by
  sorry

end OMA.S_mse_2441942
