import Mathlib

/-!
# A group in which ab = ca implies b = c is abelian

The question asks for a proof that a group `G` in which `ab = ca` implies `b = c` for all `a b c` is abelian.
Formalized here: for a group `G` with that cancellation property, `x * y = y * x` for all `x y`.

Source: https://math.stackexchange.com/questions/1373359
-/

namespace OMA.S_mse_1373359

theorem main : ∀ (G : Type) [Group G], (∀ a b c : G, a * b = c * a → b = c) → ∀ x y : G, x * y = y * x := by
  sorry

end OMA.S_mse_1373359
