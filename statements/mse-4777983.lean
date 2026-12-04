import Mathlib

/-!
# A^n = [[n+1, n], [-n, 1-n]] for A = [[2, 1], [-1, 0]]

The question asks to prove by induction that if `A = [[2, 1], [-1, 0]]` then for all `n ∈ ℕ`, `A^n = [[n+1, n], [-n, 1-n]]`.
Formalized here as integer `2 × 2` matrices.

Source: https://math.stackexchange.com/questions/4777983
-/

namespace OMA.S_mse_4777983

theorem main : ∀ n : ℕ, (!![2, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ n = !![(n : ℤ) + 1, n; -n, 1 - n] := by
  sorry

end OMA.S_mse_4777983
