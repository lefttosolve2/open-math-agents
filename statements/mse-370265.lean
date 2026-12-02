import Mathlib

/-!
# An abelian group of order 6 has an element of order 6

The question asks for a proof that an abelian group of order 6 has an element of order 6.
Formalized here: for a commutative group `G` with `Nat.card G = 6`, some element has order `6`.

Source: https://math.stackexchange.com/questions/370265
-/

namespace OMA.S_mse_370265

theorem main : ∀ (G : Type) [CommGroup G], Nat.card G = 6 → ∃ g : G, orderOf g = 6 := by
  sorry

end OMA.S_mse_370265
