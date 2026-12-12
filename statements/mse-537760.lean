import Mathlib

/-!
# A normal subgroup of G meets a subgroup H in a normal subgroup of H

The question asks for a proof that `H ∩ N` is a normal subgroup of `H` for `H ≤ G` and `N` normal in `G`.
Formalized here: `N.subgroupOf H`, the subgroup of `H` formed by the elements of `H` lying in `N`, is normal.

Source: https://math.stackexchange.com/questions/537760
-/

namespace OMA.S_mse_537760

theorem main : ∀ (G : Type) [Group G] (H N : Subgroup G), N.Normal → (N.subgroupOf H).Normal := by
  sorry

end OMA.S_mse_537760
