import Mathlib

/-!
# A normal maximal subgroup has prime index

The question takes a maximal subgroup `M` of a group `G` that is normal and asks to show that `[G : M]` is finite and prime.
Formalized here with maximality as `IsCoatom M` in the subgroup lattice; `Nat.Prime M.index` also gives finiteness, since `index` is `0` for infinite index.

Source: https://math.stackexchange.com/questions/213358
-/

namespace OMA.S_mse_213358

theorem main : ∀ (G : Type) [Group G] (M : Subgroup G), M.Normal → IsCoatom M → M.index.Prime := by
  sorry

end OMA.S_mse_213358
