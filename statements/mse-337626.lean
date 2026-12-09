import Mathlib

/-!
# a² = e and ab⁴a = b⁷ imply b³³ = e

The question: prove that if `a² = e` and `ab⁴a = b⁷`, then `b³³ = e`, where `e` is the identity of a group. Conjugating by `a` (which is its own inverse) gives `b⁴ = ab⁷a`, so `b¹⁶ = ab²⁸a = (ab⁴a)⁷ = b⁴⁹`.

Source: https://math.stackexchange.com/questions/337626
-/

namespace OMA.S_mse_337626

theorem main : ∀ (G : Type*) [Group G] (a b : G), a ^ 2 = 1 → a * b ^ 4 * a = b ^ 7 → b ^ 33 = 1 := by
  sorry

end OMA.S_mse_337626
