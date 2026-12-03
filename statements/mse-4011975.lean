import Mathlib

/-!
# K normal in G and K <= H gives K normal in H

The question asks to show that if `K ≤ H ≤ G` and `K ◁ G` then `K ◁ H`.
Formalized here: for subgroups `K ≤ H` of `G` with `K` normal, `K.subgroupOf H` is normal.

Source: https://math.stackexchange.com/questions/4011975
-/

namespace OMA.S_mse_4011975

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G), K ≤ H → K.Normal → (K.subgroupOf H).Normal := by
  sorry

end OMA.S_mse_4011975
