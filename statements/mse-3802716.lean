import Mathlib

/-!
# Quadrilateral sides: a² + b² + c² + d² < 2(ab + ac + ad + bc + bd + cd)

The question asks: given four edge-lengths `a ≤ b ≤ c ≤ d` of a quadrangle, prove that `a² + b² + c² + d² < 2(ab + ac + ad + bc + bd + cd)`.
Formalized here with the quadrangle condition stated as positive lengths with the longest side shorter than the sum of the other three, `d < a + b + c`.

Source: https://math.stackexchange.com/questions/3802716
-/

namespace OMA.S_mse_3802716

theorem main : ∀ a b c d : ℝ, 0 < a → a ≤ b → b ≤ c → c ≤ d → d < a + b + c → a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 < 2 * (a * b + a * c + a * d + b * c + b * d + c * d) := by
  sorry

end OMA.S_mse_3802716
