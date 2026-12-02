import Mathlib

/-!
# A finite subgroup of order coprime to the index of a normal subgroup lies in it

The question asks for a proof that if `N ⊴ G` has finite index and `H` is a finite subgroup whose order is
coprime to `[G : N]`, then `H ≤ N`.
Formalized here: that statement.

Source: https://math.stackexchange.com/questions/937193
-/

namespace OMA.S_mse_937193

theorem main : ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (H : Subgroup G), Finite H →
    Nat.Coprime (Nat.card H) N.index → H ≤ N := by
  sorry

end OMA.S_mse_937193
