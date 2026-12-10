import Mathlib

/-!
# A subgroup of order n-1 in a group of order n forces n = 2

The question asks to prove that if `G` is a group of size `n` and `H ≤ G` has order `n - 1`, then `n = 2`.
Formalized here: for a group `G` and subgroup `H` with `Nat.card H = Nat.card G - 1`, `Nat.card G = 2`.

Source: https://math.stackexchange.com/questions/482046
-/

namespace OMA.S_mse_482046

theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Nat.card H = Nat.card G - 1 → Nat.card G = 2 := by
  sorry

end OMA.S_mse_482046
