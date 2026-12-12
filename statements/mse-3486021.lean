import Mathlib

/-!
# The solution x = a^-1 b of a x = b is unique

The question asks why `x = a^-1 b` is the unique solution of `a x = b` in a group.
Formalized here: for `a b` in a group, there is exactly one `x` with `a * x = b`.

Source: https://math.stackexchange.com/questions/3486021
-/

namespace OMA.S_mse_3486021

theorem main : ∀ (G : Type) [Group G] (a b : G), ∃! x : G, a * x = b := by
  sorry

end OMA.S_mse_3486021
