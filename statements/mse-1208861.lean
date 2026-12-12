import Mathlib

/-!
# For 2 × 2 matrices, A invertible and AB = 2BA force B singular

The question: `A, B` are `2 × 2` matrices, `A` is invertible and `AB = 2BA`; prove `B` is not invertible. Stated for real matrices. Taking determinants, `det A det B = 4 det B det A`, so `det A det B = 0`, and `det A ≠ 0` gives `det B = 0`.

Source: https://math.stackexchange.com/questions/1208861
-/

namespace OMA.S_mse_1208861

theorem main : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A → A * B = (2 : ℝ) • (B * A) → ¬ IsUnit B := by
  sorry

end OMA.S_mse_1208861
