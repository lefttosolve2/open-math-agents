import Mathlib

/-!
# Quotient of an abelian group is abelian

The question (Herstein) asks to prove that if `G` is abelian and `N` a subgroup then `G/N` is abelian.
Formalized here: for a commutative group `G` and a subgroup `N`, any two elements `a b` of `G ⧸ N` commute.

Source: https://math.stackexchange.com/questions/356997
-/

namespace OMA.S_mse_356997

theorem main : ∀ (G : Type) [CommGroup G] (N : Subgroup G) (a b : G ⧸ N), a * b = b * a := by
  sorry

end OMA.S_mse_356997
