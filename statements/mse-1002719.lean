import Mathlib

/-!
# f ∘ f = id does not force f = id

The question asks whether an iterated function `f ∘ f` equal to the identity forces `f` to be the identity.
Formalized here as the negation of that claim for functions `ℝ → ℝ` (it fails for `f x = -x`).

Source: https://math.stackexchange.com/questions/1002719
-/

namespace OMA.S_mse_1002719

theorem main : ¬ ∀ f : ℝ → ℝ, f ∘ f = id → f = id := by
  sorry

end OMA.S_mse_1002719
