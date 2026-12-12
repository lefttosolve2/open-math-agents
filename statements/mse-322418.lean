import Mathlib

/-!
# The center of a group is never a maximal subgroup

The question asks to prove that `Z(G)` is not a maximal subgroup of `G`.
Formalized here for every group `G`: the center is not a coatom of the subgroup lattice.

Source: https://math.stackexchange.com/questions/322418
-/

namespace OMA.S_mse_322418

theorem main : ∀ (G : Type) [Group G], ¬ IsCoatom (Subgroup.center G) := by
  sorry

end OMA.S_mse_322418
