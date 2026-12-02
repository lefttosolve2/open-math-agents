import Mathlib

/-!
# If f(f(x)) = x then f is onto

The question asks whether `f : X → X` with `f(f(x)) = x` must be onto. It is.
Formalized here: `f` is surjective.

Source: https://math.stackexchange.com/questions/3777705
-/

namespace OMA.S_mse_3777705

theorem main : ∀ (X : Type) (f : X → X), (∀ x, f (f x) = x) → Function.Surjective f := by
  sorry

end OMA.S_mse_3777705
