import Mathlib

/-!
# S ⊆ ∅ implies S = ∅

The question asks: to prove that `S ⊆ ∅` implies `S = ∅`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/330676
-/

namespace OMA.S_mse_330676

theorem main : ∀ (α : Type) (S : Set α), S ⊆ ∅ → S = ∅ := by
  sorry

end OMA.S_mse_330676
