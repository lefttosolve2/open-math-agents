import Mathlib

/-!
# x smaller than all positive numbers implies x ≤ 0

The question asks about a number `x` that is smaller than all positive numbers.
Formalized here: if `x < ε` for every `ε > 0` then `x ≤ 0`.

Source: https://math.stackexchange.com/questions/2229335
-/

namespace OMA.S_mse_2229335

theorem main : ∀ x : ℝ, (∀ ε : ℝ, 0 < ε → x < ε) → x ≤ 0 := by
  sorry

end OMA.S_mse_2229335
