import Mathlib

/-!
# If A + B = AB for square matrices, then AB = BA

The question: `A` and `B` are `n × n` matrices with `A + B = AB`; show `AB = BA`. Formalized over `ℝ`. Then `(A − I)(B − I) = AB − A − B + I = I`, so `(B − I)(A − I) = I` as well, i.e. `BA = A + B = AB`.

Source: https://math.stackexchange.com/questions/2231489
-/

namespace OMA.S_mse_2231489

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A + B = A * B → A * B = B * A := by
  sorry

end OMA.S_mse_2231489
