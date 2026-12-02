import Mathlib

/-!
# In a group, ab = 1 implies ba = 1

The question asks how to show that in a group `G` with identity `1`, `ab = 1` implies `ba = 1`.
Formalized here: for elements `a b` of a group, `a * b = 1 → b * a = 1`.

Source: https://math.stackexchange.com/questions/70924
-/

namespace OMA.S_mse_70924

theorem main : ∀ (G : Type) [Group G] (a b : G), a * b = 1 → b * a = 1 := by
  sorry

end OMA.S_mse_70924
