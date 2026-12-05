import Mathlib

/-!
# |A| <= |B| implies |P(A)| <= |P(B)|

The question asks to show that `|A| ≤ |B|` implies `|𝒫(A)| ≤ |𝒫(B)|`.
Formalized here: if there is an embedding `α ↪ β` then there is an embedding `Set α ↪ Set β`.

Source: https://math.stackexchange.com/questions/3407333
-/

namespace OMA.S_mse_3407333

theorem main : ∀ (α β : Type), Nonempty (α ↪ β) → Nonempty (Set α ↪ Set β) := by
  sorry

end OMA.S_mse_3407333
