import Mathlib

/-!
# Complex a, b, c of distinct moduli with real power sums 1, 2, 3 are real

The question asks: let `a, b, c` be complex numbers with distinct magnitudes such that `a+b+c`, `a^2+b^2+c^2`, `a^3+b^3+c^3` are real; prove that `a, b, c` are real.
Formalized here with "real" as imaginary part zero and magnitude as the complex norm.

Source: https://math.stackexchange.com/questions/1325220
-/

namespace OMA.S_mse_1325220

theorem main : ∀ a b c : ℂ, ‖a‖ ≠ ‖b‖ → ‖b‖ ≠ ‖c‖ → ‖a‖ ≠ ‖c‖ → (a + b + c).im = 0 → (a ^ 2 + b ^ 2 + c ^ 2).im = 0 → (a ^ 3 + b ^ 3 + c ^ 3).im = 0 → a.im = 0 ∧ b.im = 0 ∧ c.im = 0 := by
  sorry

end OMA.S_mse_1325220
