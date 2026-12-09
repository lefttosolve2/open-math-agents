import Mathlib

/-!
# a³/b + b³/c + c³/a ≥ ab + bc + ca for a, b, c > 0

The question asks: if `a, b, c > 0`, prove that `a³/b + b³/c + c³/a ≥ ab + bc + ca`.

Source: https://math.stackexchange.com/questions/3636462
-/

namespace OMA.S_mse_3636462

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 3 / b + b ^ 3 / c + c ^ 3 / a ≥ a * b + b * c + c * a := by
  sorry

end OMA.S_mse_3636462
