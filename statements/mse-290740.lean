import Mathlib

/-!
# 2A(B − A) = A + B for square matrices implies AB = BA

The question: let `A, B` be complex matrices with `2A(B − A) = A + B`; prove `AB = BA`. Formalized for `n × n` complex matrices. The hypothesis says `(2A − I)(B − A − I) = I`, so the two factors also commute to `I`, which gives `2BA = 2AB`.

Source: https://math.stackexchange.com/questions/290740
-/

namespace OMA.S_mse_290740

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), 2 * A * (B - A) = A + B → A * B = B * A := by
  sorry

end OMA.S_mse_290740
