import Mathlib

/-!
# A group of order 39 has a subgroup of order 3

The question: prove that a group `G` of order `39` has a subgroup of order `3`. Stated for a finite group with `Nat.card G = 39`. `3` is a prime dividing `39`, so by Cauchy’s theorem some `g` has order `3`, and the cyclic subgroup it generates has order `3`.

Source: https://math.stackexchange.com/questions/1581626
-/

namespace OMA.S_mse_1581626

theorem main : ∀ (G : Type) [Group G] [Finite G], Nat.card G = 39 → ∃ H : Subgroup G, Nat.card H = 3 := by
  sorry

end OMA.S_mse_1581626
