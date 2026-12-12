import Mathlib

/-!
# A function ℤ → ℤ that is surjective but not injective

The question asks for an example of a function from `ℤ` to `ℤ` that is surjective but not injective.
Formalized here as the existence of such a function (the proof uses `n ↦ ⌊n/2⌋`).

Source: https://math.stackexchange.com/questions/1173024
-/

namespace OMA.S_mse_1173024

theorem main : ∃ f : ℤ → ℤ, Function.Surjective f ∧ ¬ Function.Injective f := by
  sorry

end OMA.S_mse_1173024
