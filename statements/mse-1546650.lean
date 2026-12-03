import Mathlib

/-!
# The centralizer of H is contained in the normalizer of H

The question asks to show that `C_G(H)` is a subgroup of `N_G(H)`.
Formalized here: for a subgroup `H` of a group `G`, `Subgroup.centralizer H ≤ Subgroup.normalizer H`.

Source: https://math.stackexchange.com/questions/1546650
-/

namespace OMA.S_mse_1546650

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), Subgroup.centralizer (H : Set G) ≤ Subgroup.normalizer (H : Set G) := by
  sorry

end OMA.S_mse_1546650
