import Mathlib

/-!
# 1 ≤ a ≤ b ≤ c ≤ d ≤ 3 ⟹ a² + b² + c² + d² ≤ ab + ac + ad + bc + bd + cd

The question asks: given four real numbers `a, b, c, d` with `1 ≤ a ≤ b ≤ c ≤ d ≤ 3`, prove that `a² + b² + c² + d² ≤ ab + ac + ad + bc + bd + cd`.

Source: https://math.stackexchange.com/questions/3801666
-/

namespace OMA.S_mse_3801666

theorem main : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ 3 → a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ a * b + a * c + a * d + b * c + b * d + c * d := by
  sorry

end OMA.S_mse_3801666
