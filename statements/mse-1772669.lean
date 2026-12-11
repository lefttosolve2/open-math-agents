import Mathlib

/-!
# |a|² = a·b = b·c = 1 and a·c = 2 ⟹ |a + b + c| ≥ 4

The question asks: for three vectors with `|a|² = a·b = b·c = 1` and `a·c = 2`, show that `|a + b + c| ≥ 4`.
Formalized here in any real inner product space.

Source: https://math.stackexchange.com/questions/1772669
-/

namespace OMA.S_mse_1772669

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E), ‖a‖ ^ 2 = 1 → inner ℝ a b = 1 → inner ℝ b c = 1 → inner ℝ a c = 2 → ‖a + b + c‖ ≥ 4 := by
  sorry

end OMA.S_mse_1772669
