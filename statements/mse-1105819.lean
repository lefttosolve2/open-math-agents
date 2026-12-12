import Mathlib

/-!
# A surjective idempotent map is the identity

The question asks for a proof that a surjective function `f : A → A` with `f ∘ f = f` is the identity.
Formalized here: that statement for any type `A`.

Source: https://math.stackexchange.com/questions/1105819
-/

namespace OMA.S_mse_1105819

theorem main : ∀ (A : Type) (f : A → A), Function.Surjective f → f ∘ f = f → f = id := by
  sorry

end OMA.S_mse_1105819
