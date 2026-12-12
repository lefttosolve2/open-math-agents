import Mathlib

/-!
# The quaternion group Q₈ is non-abelian with G/Z(G) abelian

The question: find a non-abelian group `G` with `G/Z(G)` abelian, that is, with every commutator in the center. Stated: there is a group with two non-commuting elements in which every commutator `aba⁻¹b⁻¹` lies in `Z(G)` (equivalent to `G/Z(G)` being abelian). The quaternion group `Q₈` is one; it is finite, so `G/Z(G)` is also finitely generated, which covers the asker's follow-up.

Source: https://math.stackexchange.com/questions/780802
-/

namespace OMA.S_mse_780802

theorem main : ∃ (G : Type) (_ : Group G), (∃ a b : G, a * b ≠ b * a) ∧ ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center G := by
  sorry

end OMA.S_mse_780802
