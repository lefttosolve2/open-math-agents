import Mathlib

/-!
# {1, (12), (23), (13)} is not a subgroup of S₃

The question: decide whether `{(1), (12), (23), (13)}` is a subgroup of `S₃`. It is not: `(12)(23)` is a 3-cycle, which is not in the set. Points are labelled `0, 1, 2` in `Fin 3`.

Source: https://math.stackexchange.com/questions/2631056
-/

namespace OMA.S_mse_2631056

theorem main : ¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} := by
  sorry

end OMA.S_mse_2631056
