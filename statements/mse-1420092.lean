import Mathlib

/-!
# The size of a Cartesian product

The question asks for a proof that the size of a Cartesian product is the product of the sizes.
Formalized here: for finite sets `s, t`, `|s × t| = |s| · |t|`.

Source: https://math.stackexchange.com/questions/1420092
-/

namespace OMA.S_mse_1420092

theorem main : ∀ (α β : Type) (s : Finset α) (t : Finset β), (s ×ˢ t).card = s.card * t.card := by
  sorry

end OMA.S_mse_1420092
