import Mathlib

/-!
# The eigenvalues of a 2 by 2 matrix with A^2 = I are 1 or -1

The question asks for all eigenvalues of a `2 × 2` matrix `A` with `A^2 = I`.
Formalized here over an arbitrary field: every eigenvalue `c` of such an `A` (with a nonzero eigenvector `v`) is `1` or `-1`.

Source: https://math.stackexchange.com/questions/1198751
-/

namespace OMA.S_mse_1198751

theorem main : ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K), A ^ 2 = 1 → ∀ (c : K) (v : Fin 2 → K), v ≠ 0 → A.mulVec v = c • v → c = 1 ∨ c = -1 := by
  sorry

end OMA.S_mse_1198751
