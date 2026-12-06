import Mathlib

/-!
# If |H| = 12 and |K| = 5, then H ∩ K = {e}

The question: `H` and `K` are subgroups of `G` with `|H| = 12` and `|K| = 5`; prove `H ∩ K = {e}`. By Lagrange `|H ∩ K|` divides both `12` and `5`, hence is `1`.

Source: https://math.stackexchange.com/questions/2064516
-/

namespace OMA.S_mse_2064516

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G), Nat.card H = 12 → Nat.card K = 5 → H ⊓ K = ⊥ := by
  sorry

end OMA.S_mse_2064516
