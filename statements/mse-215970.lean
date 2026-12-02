import Mathlib

/-!
# A subgroup is normal iff it is the kernel of a homomorphism

The question asks whether it is sound to define a normal subgroup `N` as the kernel of some homomorphism.
Formalized here: for a subgroup `N` of a group `G`, `N` is normal iff `N` is the kernel of a group
homomorphism from `G` to some group.

Source: https://math.stackexchange.com/questions/215970
-/

namespace OMA.S_mse_215970

theorem main : ∀ (G : Type) [Group G] (N : Subgroup G), N.Normal ↔ ∃ (H : Type) (_ : Group H) (f : G →* H), f.ker = N := by
  sorry

end OMA.S_mse_215970
