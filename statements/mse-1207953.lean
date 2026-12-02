import Mathlib

/-!
# If A ∩ B' = ∅ then A ⊆ B

The question asks for a proof that `A ∩ B' = ∅` implies `A ⊆ B`, where `B'` is the complement of `B`.
Formalized here: for sets `A`, `B` of a type, `A ∩ Bᶜ = ∅ → A ⊆ B`.

Source: https://math.stackexchange.com/questions/1207953
-/

namespace OMA.S_mse_1207953

theorem main : ∀ (α : Type) (A B : Set α), A ∩ Bᶜ = ∅ → A ⊆ B := by
  sorry

end OMA.S_mse_1207953
