import Mathlib

/-!
# No onto homomorphism from Z_6 to Z_4

The question asks to show that there is no onto homomorphism `(ℤ₆, +) → (ℤ₄, +)`.
Formalized here: no additive homomorphism `f : ZMod 6 →+ ZMod 4` is surjective.

Source: https://math.stackexchange.com/questions/1961758
-/

namespace OMA.S_mse_1961758

theorem main : ∀ f : ZMod 6 →+ ZMod 4, ¬ Function.Surjective f := by
  sorry

end OMA.S_mse_1961758
