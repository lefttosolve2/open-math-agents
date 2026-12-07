import Mathlib

/-!
# If f(x + T) = f(x) + a, then f(x) = φ(x) + (a/T)x with φ T-periodic

The question: for a function `f` and numbers `T ≠ 0` and `a` with `f(x + T) = f(x) + a` for all `x` in the domain, prove that `f(x) = φ(x) + (a/T)x` where `φ` is periodic with period `T`. The domain is taken to be `ℝ`. Take `φ(x) = f(x) − (a/T)x`; then `φ(x + T) = f(x) + a − (a/T)x − a = φ(x)`.

Source: https://math.stackexchange.com/questions/2875135
-/

namespace OMA.S_mse_2875135

theorem main : ∀ (f : ℝ → ℝ) (T a : ℝ), T ≠ 0 → (∀ x, f (x + T) = f x + a) → ∃ φ : ℝ → ℝ, Function.Periodic φ T ∧ ∀ x, f x = φ x + a / T * x := by
  sorry

end OMA.S_mse_2875135
