import Mathlib

/-!
# |A| ≤ |A^S| for a nonempty set S

The question asks for a proof that `|A| ≤ |A^S|` for any `A` and any nonempty `S`.
Formalized here: if `S` is nonempty there is an injection from `A` into the functions `S → A`.

Source: https://math.stackexchange.com/questions/3655692
-/

namespace OMA.S_mse_3655692

theorem main : ∀ (A S : Type), Nonempty S → Nonempty (A ↪ (S → A)) := by
  sorry

end OMA.S_mse_3655692
