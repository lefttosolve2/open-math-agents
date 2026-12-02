import Mathlib

/-!
# Any two sets are comparable by injections

The question asks whether, for any sets `A` and `B`, there is an injection of `A` into `B` or of `B` into `A`.
Formalized here: that statement for types.

Source: https://math.stackexchange.com/questions/1215341
-/

namespace OMA.S_mse_1215341

theorem main : ∀ α β : Type, Nonempty (α ↪ β) ∨ Nonempty (β ↪ α) := by
  sorry

end OMA.S_mse_1215341
