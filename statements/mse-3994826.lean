import Mathlib

/-!
# Every infinite set has a countably infinite subset

The question asks for a proof that every infinite set has a countably infinite subset.
Formalized here: an infinite set `S` contains a countable infinite subset `T`.

Source: https://math.stackexchange.com/questions/3994826
-/

namespace OMA.S_mse_3994826

theorem main : ∀ (α : Type) (S : Set α), S.Infinite → ∃ T : Set α, T ⊆ S ∧ T.Countable ∧ T.Infinite := by
  sorry

end OMA.S_mse_3994826
