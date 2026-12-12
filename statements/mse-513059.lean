import Mathlib

/-!
# The image of a normal subgroup under an automorphism is normal

The question asks for a proof that if `T` is an automorphism of `G` and `N` is normal in `G`, then
`T(N)` is a normal subgroup of `G`.
Formalized here: for a group automorphism `T : G ≃* G` and normal `N`, `N.map T` is normal.

Source: https://math.stackexchange.com/questions/513059
-/

namespace OMA.S_mse_513059

theorem main : ∀ (G : Type) [Group G] (T : G ≃* G) (N : Subgroup G), N.Normal → (N.map T.toMonoidHom).Normal := by
  sorry

end OMA.S_mse_513059
