import Mathlib

/-!
# a²/(b-1) + b²/(c-1) + d²/(e-1) + c²/(a-1) + e²/(d-1) ≥ 20 for a, ..., e > 1

The question: if `a, b, c, d, e > 1`, prove `a²/(b-1) + b²/(c-1) + d²/(e-1) + c²/(a-1) + e²/(d-1) ≥ 20`.

Source: https://math.stackexchange.com/questions/1913873
-/

namespace OMA.S_mse_1913873

theorem main : ∀ a b c d e : ℝ, 1 < a → 1 < b → 1 < c → 1 < d → 1 < e → 20 ≤ a ^ 2 / (b - 1) + b ^ 2 / (c - 1) + d ^ 2 / (e - 1) + c ^ 2 / (a - 1) + e ^ 2 / (d - 1) := by
  sorry

end OMA.S_mse_1913873
