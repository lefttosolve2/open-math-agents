import Mathlib

/-!
# The index |G : Z(G)| cannot be prime

The question: for a group `G`, show `|G : Z(G)|` cannot be prime. Stated for any group (an infinite index is `0` in Lean, which is not prime). If the index were a prime, `G/Z(G)` would be cyclic, so `G` would be abelian, so `Z(G) = G` and the index would be `1`.

Source: https://math.stackexchange.com/questions/1550304
-/

namespace OMA.S_mse_1550304

theorem main : ∀ (G : Type) [Group G], ¬ (Subgroup.center G).index.Prime := by
  sorry

end OMA.S_mse_1550304
