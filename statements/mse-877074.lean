import Mathlib

/-!
# The solution of u = 1 - u', u(0) = 0 tends to 1

The question takes a solution of `u(x) = 1 - u'(x)` on `ℝ` with `u(0) = 0` and asks to prove `u(x) → 1` as `x → ∞`.
Formalized here as: every differentiable `u : ℝ → ℝ` with `u x = 1 - deriv u x` for all `x` and `u 0 = 0` tends to `1` at `+∞`.

Source: https://math.stackexchange.com/questions/877074
-/

namespace OMA.S_mse_877074

theorem main : ∀ u : ℝ → ℝ, Differentiable ℝ u → (∀ x, u x = 1 - deriv u x) → u 0 = 0 → Filter.Tendsto u Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_877074
