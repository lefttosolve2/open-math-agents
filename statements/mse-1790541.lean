import Mathlib

/-!
# ∑ 1/(1-a) ≥ ∑ 2/(1+a) when a + b + c = 1

The question asks: let `a, b, c` be positive numbers with `a + b + c = 1`. Show `1/(1-a) + 1/(1-b) + 1/(1-c) ≥ 2/(1+a) + 2/(1+b) + 2/(1+c)`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/1790541
-/

namespace OMA.S_mse_1790541

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 → 1 / (1 - a) + 1 / (1 - b) + 1 / (1 - c) ≥ 2 / (1 + a) + 2 / (1 + b) + 2 / (1 + c) := by
  sorry

end OMA.S_mse_1790541
