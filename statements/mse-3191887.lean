import Mathlib

/-!
# A countable union of countable sets is countable

The question asks about countability of a denumerable union of countable sets.
Formalized here: for sets `s n` indexed by `ℕ`, each countable, the union is countable.

Source: https://math.stackexchange.com/questions/3191887
-/

namespace OMA.S_mse_3191887

theorem main : ∀ (α : Type) (s : ℕ → Set α), (∀ n, (s n).Countable) → (⋃ n, s n).Countable := by
  sorry

end OMA.S_mse_3191887
