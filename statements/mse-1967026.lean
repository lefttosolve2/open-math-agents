import Mathlib

/-!
# A subgroup is contained in its own normalizer

The question asks whether the normalizer of a subgroup `A` of `G` contains `A` itself.
Formalized here: for a subgroup `A` of `G`, `A ≤ Subgroup.normalizer A`.

Source: https://math.stackexchange.com/questions/1967026
-/

namespace OMA.S_mse_1967026

theorem main : ∀ (G : Type) [Group G] (A : Subgroup G), A ≤ Subgroup.normalizer (A : Set G) := by
  sorry

end OMA.S_mse_1967026
