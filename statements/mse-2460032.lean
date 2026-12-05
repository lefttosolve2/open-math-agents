import Mathlib

/-!
# a^[G:N] lies in a normal subgroup N

The question asks for a proof that if `N` is a normal subgroup of the finite group `G` with `[G:N] = k` then
`a^k ∈ N` for all `a ∈ G`.
Formalized here: for a normal subgroup `N` of a group `G`, `a ^ N.index ∈ N`.

Source: https://math.stackexchange.com/questions/2460032
-/

namespace OMA.S_mse_2460032

theorem main : ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (a : G), a ^ N.index ∈ N := by
  sorry

end OMA.S_mse_2460032
