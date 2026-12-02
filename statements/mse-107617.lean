import Mathlib

/-!
# A subset of a countable set is countable

The question asks for the details of why an infinite subset of a countable set is countable.
Formalized here: a subset `S` of a countable set `T` is countable.

Source: https://math.stackexchange.com/questions/107617
-/

namespace OMA.S_mse_107617

theorem main : ∀ (α : Type) (S T : Set α), T.Countable → S ⊆ T → S.Countable := by
  sorry

end OMA.S_mse_107617
