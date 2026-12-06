import Mathlib

/-!
# If f is continuous on [a, b] and ∫ₐᵇ f² = 0, then f = 0 on [a, b]

The question: `f` is real-valued and continuous on `[a, b]`; prove that if `∫_a^b f(x)² dx = 0` then `f(x) = 0` for all `x ∈ [a, b]`. Added hypothesis: `a < b` (the question means a genuine interval; for `a = b` the integral is `0` whatever `f(a)` is). If `f(c) ≠ 0` at some `c ∈ [a, b]`, then `0 = ∫ 0 < ∫ f²` by the strict comparison theorem for continuous functions.

Source: https://math.stackexchange.com/questions/1889443
-/

namespace OMA.S_mse_1889443

theorem main : ∀ (f : ℝ → ℝ) (a b : ℝ), a < b → ContinuousOn f (Set.Icc a b) → ∫ x in a..b, f x ^ 2 = 0 → ∀ x ∈ Set.Icc a b, f x = 0 := by
  sorry

end OMA.S_mse_1889443
