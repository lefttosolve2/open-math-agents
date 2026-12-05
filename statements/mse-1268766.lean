import Mathlib

/-!
# (A x B) intersect (C x D) = (A intersect C) x (B intersect D)

The question asks for a proof that `(A × B) ∩ (C × D) = (A ∩ C) × (B ∩ D)`.
Formalized here: that equality of sets of pairs.

Source: https://math.stackexchange.com/questions/1268766
-/

namespace OMA.S_mse_1268766

theorem main : ∀ (α β : Type) (A C : Set α) (B D : Set β),
    (A ×ˢ B) ∩ (C ×ˢ D) = (A ∩ C) ×ˢ (B ∩ D) := by
  sorry

end OMA.S_mse_1268766
