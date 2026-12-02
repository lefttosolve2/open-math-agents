import Mathlib

/-!
# H normal in K implies K is contained in N(H)

The question concerns the fact that if `H ◁ K` for subgroups `H, K` of `G`, then `K ⊆ N(H)`, the normalizer of `H`.
Formalized here: for subgroups `H K` of a group `G` with `H ≤ K` and `H` normal in `K` (`(H.subgroupOf K).Normal`), `K ≤ Subgroup.normalizer (H : Set G)`.

Source: https://math.stackexchange.com/questions/1225405
-/

namespace OMA.S_mse_1225405

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G), H ≤ K → (H.subgroupOf K).Normal → K ≤ Subgroup.normalizer (H : Set G) := by
  sorry

end OMA.S_mse_1225405
