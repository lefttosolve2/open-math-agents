import Mathlib

/-!
# f(x) = x on ℚ, −x off ℚ, is discontinuous at every x ≠ 0

The question: prove that `f(x) = x` for rational `x` and `f(x) = −x` for irrational `x` is discontinuous at every `x ≠ 0`. The function is given by these two rules. Rationals and irrationals are both dense, so continuity at `x` would force `f(x) = x` (limit along rationals) and `f(x) = −x` (limit along irrationals), hence `x = 0`.

Source: https://math.stackexchange.com/questions/123712
-/

namespace OMA.S_mse_123712

theorem main : ∀ f : ℝ → ℝ, (∀ q : ℚ, f q = q) → (∀ t : ℝ, Irrational t → f t = -t) → ∀ x : ℝ, x ≠ 0 → ¬ ContinuousAt f x := by
  sorry

end OMA.S_mse_123712
