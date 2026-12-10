import Mathlib

/-!
# a + b + c = 1 implies ab + bc + ca <= 1/3

The question asks for a proof via AM-GM that `ab + bc + ca ≤ 1/3` for positive `a, b, c` with `a + b + c = 1`.
Formalized here: for positive reals `a b c` with `a + b + c = 1`, `a * b + b * c + c * a ≤ 1 / 3`.

Source: https://math.stackexchange.com/questions/4324724
-/

namespace OMA.S_mse_4324724

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 → a * b + b * c + c * a ≤ 1 / 3 := by
  sorry

end OMA.S_mse_4324724
