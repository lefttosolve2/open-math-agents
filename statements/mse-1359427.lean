import Mathlib

/-!
# Ex falso: ⊥ → A

The question asks what a proof of `⊥ → A` looks like.
Formalized here: for every proposition `A`, `False → A`.

Source: https://math.stackexchange.com/questions/1359427
-/

namespace OMA.S_mse_1359427

theorem main : ∀ A : Prop, False → A := by
  sorry

end OMA.S_mse_1359427
