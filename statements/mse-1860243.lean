import Mathlib

/-!
# In an abelian group, the elements of order dividing 12 form a subgroup

The question: `G` is abelian and `H = {g ∈ G : |g| divides 12}`; prove `H` is a subgroup. Stated as the three subgroup conditions. `|g| ∣ 12 ⟺ g¹² = 1`; `(ab)¹² = a¹²b¹² = 1` in an abelian group, and `|g⁻¹| = |g|`.

Source: https://math.stackexchange.com/questions/1860243
-/

namespace OMA.S_mse_1860243

theorem main : ∀ (G : Type) [CommGroup G], orderOf (1 : G) ∣ 12 ∧ (∀ a b : G, orderOf a ∣ 12 → orderOf b ∣ 12 → orderOf (a * b) ∣ 12) ∧ (∀ a : G, orderOf a ∣ 12 → orderOf a⁻¹ ∣ 12) := by
  sorry

end OMA.S_mse_1860243
