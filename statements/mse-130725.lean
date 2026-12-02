import Mathlib

/-!
# A group of order 5 is abelian

The question asks to show that a group of order 5 is always abelian.
Formalized here: a group `G` with `Nat.card G = 5` has `a * b = b * a` for all `a b`.

Source: https://math.stackexchange.com/questions/130725
-/

namespace OMA.S_mse_130725

theorem main : ∀ (G : Type) [Group G], Nat.card G = 5 → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_130725
