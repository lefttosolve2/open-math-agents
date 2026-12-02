import Mathlib

/-!
# A non-cyclic group of order 10 has an element of order 5

The question asks how to show that a non-cyclic group of order 10 contains an element of order 5.
Formalized here: for a finite group `G` with `10` elements that is not cyclic, there is `g : G` with `orderOf g = 5`.

Source: https://math.stackexchange.com/questions/1510852
-/

namespace OMA.S_mse_1510852

theorem main : ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = 10 → ¬ IsCyclic G → ∃ g : G, orderOf g = 5 := by
  sorry

end OMA.S_mse_1510852
