import Mathlib

/-!
# Two subgroups of prime order meet trivially or are equal

The question asks to show that for subgroups `H, K` of order `p` (prime), either `H ∩ K = {e}` or `H = K`.
Formalized here: for subgroups `H K` with `Nat.card H = p` and `Nat.card K = p`, `H ⊓ K = ⊥ ∨ H = K`.

Source: https://math.stackexchange.com/questions/392436
-/

namespace OMA.S_mse_392436

theorem main : ∀ (G : Type) [Group G] (p : ℕ) [Fact p.Prime] (H K : Subgroup G), Nat.card H = p → Nat.card K = p → H ⊓ K = ⊥ ∨ H = K := by
  sorry

end OMA.S_mse_392436
