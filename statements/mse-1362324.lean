import Mathlib

/-!
# Over a field, a non-invertible square matrix is a left and right zero divisor

The question: is every non-invertible square matrix a zero divisor? Stated over any field: if `A` is not invertible, there are nonzero `B`, `C` with `AB = 0` and `CA = 0`. Here `det A = 0`, so `Av = 0` and `wA = 0` for some nonzero vectors `v`, `w`; take `B` with every column `v` and `C` with every row `w`.

Source: https://math.stackexchange.com/questions/1362324
-/

namespace OMA.S_mse_1362324

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K), ¬ IsUnit A → (∃ B : Matrix (Fin n) (Fin n) K, B ≠ 0 ∧ A * B = 0) ∧ (∃ C : Matrix (Fin n) (Fin n) K, C ≠ 0 ∧ C * A = 0) := by
  sorry

end OMA.S_mse_1362324
