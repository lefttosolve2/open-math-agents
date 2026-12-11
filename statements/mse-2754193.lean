import Mathlib

/-!
# Every subgroup of a cyclic group is normal

The question asks: if `G = ⟨x⟩` and `H ≤ G`, is `H` normal in `G`?
Formalized here: in a cyclic group, every subgroup is normal.

Source: https://math.stackexchange.com/questions/2754193
-/

namespace OMA.S_mse_2754193

theorem main : ∀ (G : Type) [Group G] [IsCyclic G] (H : Subgroup G), H.Normal := by
  sorry

end OMA.S_mse_2754193
