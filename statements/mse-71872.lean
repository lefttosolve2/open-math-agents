import Mathlib

/-!
# The union of two subspaces is a subspace only when one contains the other

The question asks why the union of two vector subspaces need not be a subspace. Stated in full for a vector space over any field: the union of subspaces `U` and `W` is (the carrier of) a subspace exactly when `U ⊆ W` or `W ⊆ U`; so for two subspaces neither of which contains the other, the union is not a subspace. If `u ∈ U ∖ W` and `w ∈ W ∖ U`, then `u + w` lies in neither.

Source: https://math.stackexchange.com/questions/71872
-/

namespace OMA.S_mse_71872

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V), (∃ S : Submodule K V, (S : Set V) = (U : Set V) ∪ (W : Set V)) ↔ U ≤ W ∨ W ≤ U := by
  sorry

end OMA.S_mse_71872
