import Mathlib

/-!
# Solutions of x = (x^2 + 1)/198 lie between 1/198 and 199.99(49)

The question asks, without a calculator, for a proof that every `x` with `x = (x^2 + 1)/198` lies between `1/198` and `199.99494949...` (which is `39599/198`).
Formalized here: for real `x`, `x = (x^2+1)/198` gives `1/198 < x < 39599/198`.

Source: https://math.stackexchange.com/questions/1594223
-/

namespace OMA.S_mse_1594223

theorem main : ∀ x : ℝ, x = (x ^ 2 + 1) / 198 → 1 / 198 < x ∧ x < 39599 / 198 := by
  sorry

end OMA.S_mse_1594223
