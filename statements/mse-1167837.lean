import Mathlib

/-!
# Elements of normal subgroups with trivial intersection commute

The question asks for a proof that if `H` and `N` are normal subgroups of a group `G` with `H ∩ N = {e}`,
then `hn = nh` for `h ∈ H` and `n ∈ N`.
Formalized here: that statement.

Source: https://math.stackexchange.com/questions/1167837
-/

namespace OMA.S_mse_1167837

theorem main : ∀ (G : Type) [Group G] (H N : Subgroup G) [H.Normal] [N.Normal], H ⊓ N = ⊥ →
    ∀ h ∈ H, ∀ n ∈ N, h * n = n * h := by
  sorry

end OMA.S_mse_1167837
