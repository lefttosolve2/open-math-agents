import Mathlib

/-!
# sqrt a + sqrt b + sqrt c >= ab + bc + ca when a + b + c = 3

The question asks about the proof of `√a + √b + √c ≥ ab + bc + ca` for `a, b, c` with sum `3`.
Formalized here for non-negative reals `a, b, c` with `a + b + c = 3`.

Source: https://math.stackexchange.com/questions/2716290
-/

namespace OMA.S_mse_2716290

theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 3 → a * b + b * c + c * a ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  sorry

end OMA.S_mse_2716290
