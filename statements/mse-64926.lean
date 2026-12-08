import Mathlib

/-!
# A non-abelian group can have all its subgroups normal: the quaternion group

The question: if `G` is not commutative, must some subgroup fail to be normal? Equivalently, does "every subgroup is normal" force `G` to be abelian? No. Stated: it is not true that every group all of whose subgroups are normal is abelian. In the quaternion group `Q₈` every conjugate `hgh⁻¹` is `g` or `g⁻¹`, so every subgroup is normal, while `Q₈` is not abelian.

Source: https://math.stackexchange.com/questions/64926
-/

namespace OMA.S_mse_64926

theorem main : ¬ ∀ (G : Type) [Group G], (∀ H : Subgroup G, H.Normal) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_64926
