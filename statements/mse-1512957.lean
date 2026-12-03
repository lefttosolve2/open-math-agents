import Mathlib

/-!
# The centralizer of a equals the centralizer of a^{-1}

The question asks to prove `c(a) = c(a⁻¹)` for every element `a` of a group.
Formalized here: `Subgroup.centralizer {a} = Subgroup.centralizer {a⁻¹}`.

Source: https://math.stackexchange.com/questions/1512957
-/

namespace OMA.S_mse_1512957

theorem main : ∀ (G : Type) [Group G] (a : G), Subgroup.centralizer ({a} : Set G) = Subgroup.centralizer ({a⁻¹} : Set G) := by
  sorry

end OMA.S_mse_1512957
