import Mathlib

/-!
# If r > 0 is irrational, then r^{1/5} is irrational

The question: prove by contrapositive that if `r` is irrational then `r^{1/5}` is irrational. Stated for `r > 0`, where `r^{1/5}` is the real power. `(r^{1/5})⁵ = r`, and a rational number has a rational fifth power.

Source: https://math.stackexchange.com/questions/1762616
-/

namespace OMA.S_mse_1762616

theorem main : ∀ r : ℝ, 0 < r → Irrational r → Irrational (r ^ ((1 : ℝ) / 5)) := by
  sorry

end OMA.S_mse_1762616
