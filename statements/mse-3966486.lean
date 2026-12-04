import Mathlib

/-!
# a^4 = e and a^2 b = b a force a = e

The question asks: in a group `G`, if `a^4 = e` and `a^2 * b = b * a`, show that `a = e`.
Formalized here for any group `G` and elements `a b : G`.

Source: https://math.stackexchange.com/questions/3966486
-/

namespace OMA.S_mse_3966486

theorem main : ∀ (G : Type) [Group G] (a b : G), a ^ 4 = 1 → a ^ 2 * b = b * a → a = 1 := by
  sorry

end OMA.S_mse_3966486
