import Mathlib

/-!
# Every group of order less than 6 is abelian

The question: show that every group `G` with `|G| < 6` is abelian. Stated for finite groups. Orders `2`, `3`, `5` are prime, so `G` is cyclic; order `4 = 2²` is the square of a prime, so `G` is abelian; order `1` is trivial.

Source: https://math.stackexchange.com/questions/1216827
-/

namespace OMA.S_mse_1216827

theorem main : ∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_1216827
