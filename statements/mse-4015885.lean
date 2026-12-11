import Mathlib

/-!
# Every subset of N is finite or countably infinite

The question asks for a proof that every subset of `ℕ` is either finite or countable.
Formalized here: every `S ⊆ ℕ` is finite, or infinite and countable.

Source: https://math.stackexchange.com/questions/4015885
-/

namespace OMA.S_mse_4015885

theorem main : ∀ S : Set ℕ, S.Finite ∨ (S.Infinite ∧ S.Countable) := by
  sorry

end OMA.S_mse_4015885
