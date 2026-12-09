import Mathlib

/-!
# If AB = 2A + 3B, then rank A = rank B

The question: square matrices with `AB = 2A + 3B`; show `rank A = rank B` (the asker handled the invertible case). Stated for real `n × n` matrices. `A(B − 2I) = 3B` gives `B = A·(1/3)(B − 2I)`, so `rank B ≤ rank A`; `(A − 3I)B = 2A` gives `A = (1/2)(A − 3I)·B`, so `rank A ≤ rank B`.

Source: https://math.stackexchange.com/questions/3296776
-/

namespace OMA.S_mse_3296776

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * B = (2 : ℝ) • A + (3 : ℝ) • B → A.rank = B.rank := by
  sorry

end OMA.S_mse_3296776
