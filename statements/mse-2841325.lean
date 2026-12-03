import Mathlib

/-!
# Minimum of e given a+b+c+d+e = 8 and a²+b²+c²+d²+e² = 16

The question asks for the minimum value of `e` when `a+b+c+d+e = 8` and `a²+b²+c²+d²+e² = 16`.
Formalized here: `e ≥ 0` for every solution, and `e = 0` is attained.

Source: https://math.stackexchange.com/questions/2841325
-/

namespace OMA.S_mse_2841325

theorem main : (∀ a b c d e : ℝ, a + b + c + d + e = 8 → a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = 16 → 0 ≤ e) ∧ ∃ a b c d : ℝ, a + b + c + d + 0 = 8 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 0 ^ 2 = 16 := by
  sorry

end OMA.S_mse_2841325
