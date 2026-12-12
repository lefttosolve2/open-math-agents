import Mathlib

/-!
# A group of order 625 has an element of order 5

The question asks how to show, with basic group theory, that a group with 625 elements has an element of order 5.
Formalized here: every finite group `G` with `Fintype.card G = 625` has an element `g` with `orderOf g = 5`.

Source: https://math.stackexchange.com/questions/3477038
-/

namespace OMA.S_mse_3477038

theorem main : ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = 625 → ∃ g : G, orderOf g = 5 := by
  sorry

end OMA.S_mse_3477038
