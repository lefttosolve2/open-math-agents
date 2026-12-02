import Mathlib

/-!
# A subgroup of S_n containing A_n and an odd permutation is S_n

The question asks how to show that `H = S_n` when `H ≤ S_n` contains `A_n` and at least one odd permutation.
Formalized here: that statement for subgroups of the permutations of `Fin n`.

Source: https://math.stackexchange.com/questions/2546131
-/

namespace OMA.S_mse_2546131

theorem main : ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), alternatingGroup (Fin n) ≤ H →
    (∃ σ ∈ H, Equiv.Perm.sign σ = -1) → H = ⊤ := by
  sorry

end OMA.S_mse_2546131
