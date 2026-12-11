import Mathlib

/-!
# Invertible real n × n matrices with AB + BA = 0 force n even

The question: let `A, B ∈ Mₙ(ℝ)` be invertible with `AB + BA = 0`; show that `n` is even. Taking determinants of `AB = −BA` gives `det A det B = (−1)ⁿ det B det A`, and `det A det B ≠ 0`, so `(−1)ⁿ = 1`.

Source: https://math.stackexchange.com/questions/827671
-/

namespace OMA.S_mse_827671

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → IsUnit B.det → A * B + B * A = 0 → Even n := by
  sorry

end OMA.S_mse_827671
