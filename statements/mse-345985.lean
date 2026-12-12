import Mathlib

/-!
# S_n is not solvable for n >= 5

The question asks for a short proof that the symmetric group `S_n` is not solvable (for `n ≥ 5`).
Formalized here: for every `n ≥ 5`, `Equiv.Perm (Fin n)` is not solvable.

Source: https://math.stackexchange.com/questions/345985
-/

namespace OMA.S_mse_345985

theorem main : ∀ n : ℕ, 5 ≤ n → ¬ Group.IsSolvable (Equiv.Perm (Fin n)) := by
  sorry

end OMA.S_mse_345985
