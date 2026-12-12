import Mathlib

/-!
# A finite abelian group is solvable

The question asks how to show that a finite abelian group `G` is solvable.
Formalized here: every finite commutative group is solvable (`Group.IsSolvable G`).

Source: https://math.stackexchange.com/questions/835384
-/

namespace OMA.S_mse_835384

theorem main : ∀ (G : Type) [CommGroup G] [Finite G], Group.IsSolvable G := by
  sorry

end OMA.S_mse_835384
