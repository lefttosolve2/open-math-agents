import Mathlib

/-!
# If a group is the union of two subgroups, one of them is the whole group

The question: if `G = H ∪ K` for subgroups `H`, `K`, show that `H = G` or `K = G`. If neither holds, pick `x ∉ H` and `y ∉ K`; then `x ∈ K` and `y ∈ H`, and `xy` lies in `H` (forcing `x ∈ H`) or in `K` (forcing `y ∈ K`).

Source: https://math.stackexchange.com/questions/334405
-/

namespace OMA.S_mse_334405

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G), (H : Set G) ∪ (K : Set G) = Set.univ → H = ⊤ ∨ K = ⊤ := by
  sorry

end OMA.S_mse_334405
