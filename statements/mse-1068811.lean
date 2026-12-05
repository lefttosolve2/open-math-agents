import Mathlib

/-!
# P(A - B) = P(A) implies A and B are disjoint

The question asks to show that `𝒫(A − B) = 𝒫(A)` implies `A ∩ B = ∅`.
Formalized here: for sets `A B` with `Set.powerset (A \ B) = Set.powerset A`, `A ∩ B = ∅`.

Source: https://math.stackexchange.com/questions/1068811
-/

namespace OMA.S_mse_1068811

theorem main : ∀ (α : Type) (A B : Set α), Set.powerset (A \ B) = Set.powerset A → A ∩ B = ∅ := by
  sorry

end OMA.S_mse_1068811
