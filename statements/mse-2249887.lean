import Mathlib

/-!
# Proving the distributive law of sets

The question asks whether proving `A ∪ (B ∩ C) ⊆ (A ∪ B) ∩ (A ∪ C)` proves the distributive law of sets.
Formalized here: the distributive law itself, `A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`.

Source: https://math.stackexchange.com/questions/2249887
-/

namespace OMA.S_mse_2249887

theorem main : ∀ (α : Type) (A B C : Set α), A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  sorry

end OMA.S_mse_2249887
