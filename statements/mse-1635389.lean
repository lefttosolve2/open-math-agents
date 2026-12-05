import Mathlib

/-!
# Index of an intersection and the product HK

The question asks to show that for subgroups H and K of a finite group G, if [G : H ∩ K] = [G : H][G : K] then G = HK.
Formalized here: for subgroups H and K of a finite group G, if the index of H ⊓ K equals the product of the indices of H and K then every element of G is a product h * k with h ∈ H and k ∈ K.

Source: https://math.stackexchange.com/questions/1635389
-/

namespace OMA.S_mse_1635389

theorem main : ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G),
    (H ⊓ K).index = H.index * K.index → ∀ g : G, ∃ x ∈ H, ∃ y ∈ K, g = x * y := by
  sorry

end OMA.S_mse_1635389
