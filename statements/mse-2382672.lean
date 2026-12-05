import Mathlib

/-!
# A value when a + b + c = 0

The question asks for the value of `((b-c)/a + (c-a)/b + (a-b)/c) · (a/(b-c) + b/(c-a) + c/(a-b))` given `a + b + c = 0`.
Formalized here as the value `9`, with all denominators nonzero.

Source: https://math.stackexchange.com/questions/2382672
-/

namespace OMA.S_mse_2382672

theorem main : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → b - c ≠ 0 → c - a ≠ 0 → a - b ≠ 0 → a + b + c = 0 → ((b - c) / a + (c - a) / b + (a - b) / c) * (a / (b - c) + b / (c - a) + c / (a - b)) = 9 := by
  sorry

end OMA.S_mse_2382672
