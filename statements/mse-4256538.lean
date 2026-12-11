import Mathlib

/-!
# A fixed point of f is a value where its left inverse agrees with f

The question asks whether every solution of `f(x) = x` also solves `f⁻¹(x) = f(x)`.
Formalized here: if `g` is a left inverse of `f` and `f x = x`, then `g x = f x`.

Source: https://math.stackexchange.com/questions/4256538
-/

namespace OMA.S_mse_4256538

theorem main : ∀ (f g : ℝ → ℝ), Function.LeftInverse g f → ∀ x : ℝ, f x = x → g x = f x := by
  sorry

end OMA.S_mse_4256538
