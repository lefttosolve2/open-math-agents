import Mathlib

/-!
# a²(1 + b²) + b²(1 + c²) + c²(1 + a²) ≥ 6abc

The question asks to prove that `a²(1 + b²) + b²(1 + c²) + c²(1 + a²) ≥ 6abc`.
Formalized here for all real `a`, `b`, `c`.

Source: https://math.stackexchange.com/questions/1991311
-/

namespace OMA.S_mse_1991311

theorem main : ∀ a b c : ℝ, a ^ 2 * (1 + b ^ 2) + b ^ 2 * (1 + c ^ 2) + c ^ 2 * (1 + a ^ 2) ≥ 6 * a * b * c := by
  sorry

end OMA.S_mse_1991311
