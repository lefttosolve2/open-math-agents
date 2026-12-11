import Mathlib

/-!
# The centralizer of an element is a subgroup

The question asks: to prove that `{x | xa = ax}` is a subgroup of `G`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/89079
-/

namespace OMA.S_mse_89079

theorem main : ∀ (G : Type) [Group G] (a : G), ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x * a = a * x := by
  sorry

end OMA.S_mse_89079
