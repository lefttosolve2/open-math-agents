import Mathlib

/-!
# H/K is normal in G/K when H and K are normal and K <= H

The question asks for a proof that `H/K ⊴ G/K` for normal subgroups `K ≤ H` of `G`.
Formalized here: the image of `H` in the quotient `G ⧸ K` is a normal subgroup.

Source: https://math.stackexchange.com/questions/3803807
-/

namespace OMA.S_mse_3803807

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal], K ≤ H →
    (H.map (QuotientGroup.mk' K)).Normal := by
  sorry

end OMA.S_mse_3803807
