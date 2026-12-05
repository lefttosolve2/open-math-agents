import Mathlib

/-!
# For triangle sides, a/(b + c − a) + b/(c + a − b) + c/(a + b − c) ≥ 3

The question asks: let `a`, `b` and `c` be the three sides of a triangle; show that `a/(b + c − a) + b/(c + a − b) + c/(a + b − c) ≥ 3`.
Formalized here for positive reals satisfying the strict triangle inequalities.

Source: https://math.stackexchange.com/questions/1155955
-/

namespace OMA.S_mse_1155955

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a < b + c → b < c + a → c < a + b → a / (b + c - a) + b / (c + a - b) + c / (a + b - c) ≥ 3 := by
  sorry

end OMA.S_mse_1155955
