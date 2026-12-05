import Mathlib

/-!
# No integers satisfy (x+1)² + y² = (x+2)² + z² = (x+3)² + w² = (x+4)² + t²

The question: prove that there do not exist integers `x, y, z, w, t` that satisfy `(x + 1)² + y² = (x + 2)² + z²`, `(x + 2)² + z² = (x + 3)² + w²`, `(x + 3)² + w² = (x + 4)² + t²`. The proof derives `y² − 2z² + w² = −2` and `z² − 2w² + t² = −2` and works modulo `8`.

Source: https://math.stackexchange.com/questions/2085316
-/

namespace OMA.S_mse_2085316

theorem main : ¬ ∃ x y z w t : ℤ, (x + 1) ^ 2 + y ^ 2 = (x + 2) ^ 2 + z ^ 2 ∧ (x + 2) ^ 2 + z ^ 2 = (x + 3) ^ 2 + w ^ 2 ∧ (x + 3) ^ 2 + w ^ 2 = (x + 4) ^ 2 + t ^ 2 := by
  sorry

end OMA.S_mse_2085316
