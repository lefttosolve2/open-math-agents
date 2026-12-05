import Mathlib

/-!
# S₃ is not cyclic

The question: show that `S₃`, the permutation group on three letters, is not cyclic. A cyclic group is abelian, but the transpositions `(0 1)` and `(1 2)` do not commute.

Source: https://math.stackexchange.com/questions/492364
-/

namespace OMA.S_mse_492364

theorem main : ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
  sorry

end OMA.S_mse_492364
