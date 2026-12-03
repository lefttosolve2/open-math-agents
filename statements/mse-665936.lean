import Mathlib

/-!
# A union its complement is the universe, intersection is empty

The question asks to prove `A ∪ A' = U` and `A ∩ A' = ∅`.
Formalized here: for a set `A` in a type, `A ∪ Aᶜ = Set.univ ∧ A ∩ Aᶜ = ∅`.

Source: https://math.stackexchange.com/questions/665936
-/

namespace OMA.S_mse_665936

theorem main : ∀ (α : Type) (A : Set α), A ∪ Aᶜ = Set.univ ∧ A ∩ Aᶜ = ∅ := by
  sorry

end OMA.S_mse_665936
