import Mathlib

/-!
# If every row and every column of an m × n matrix sums to 1, then m = n

The question: `M` is an `m × n` matrix whose rows and columns all sum to `1`; show `m = n`. Formalized for real entries. Summing all entries by rows gives `m`, by columns gives `n`.

Source: https://math.stackexchange.com/questions/1916384
-/

namespace OMA.S_mse_1916384

theorem main : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) → m = n := by
  sorry

end OMA.S_mse_1916384
