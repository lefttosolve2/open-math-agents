import Mathlib

/-!
# If a² + b² + c² = −1 in a field, then d² + e² = −1 for some d, e

The question: let `F` be a field with elements satisfying `a² + b² + c² = −1`; show that there are `d, e` with `d² + e² = −1`. If `c² + 1 = 0`, take `d = c`, `e = 0`. Otherwise `(ac − b)² + (a + bc)² = (a² + b²)(c² + 1) = −(c² + 1)²`, so take `d = (ac − b)/(c² + 1)` and `e = (a + bc)/(c² + 1)`.

Source: https://math.stackexchange.com/questions/1140149
-/

namespace OMA.S_mse_1140149

theorem main : ∀ (F : Type) [Field F] (a b c : F), a ^ 2 + b ^ 2 + c ^ 2 = -1 → ∃ d e : F, d ^ 2 + e ^ 2 = -1 := by
  sorry

end OMA.S_mse_1140149
