import Mathlib

/-!
# In a group of order 20, any two subgroups of order 5 are equal

The question: let `|G| = 20` and let `H` and `K` be subgroups of `G` of order `5`. Prove that `K = H`. The proof shows that the number of Sylow 5-subgroups divides `20` and is `≡ 1 (mod 5)`, hence is `1`, and that a subgroup of order `5` is that Sylow subgroup.

Source: https://math.stackexchange.com/questions/22601
-/

namespace OMA.S_mse_22601

theorem main : ∀ (G : Type*) [Group G] [Fintype G], Fintype.card G = 20 → ∀ H K : Subgroup G, Nat.card H = 5 → Nat.card K = 5 → H = K := by
  sorry

end OMA.S_mse_22601
