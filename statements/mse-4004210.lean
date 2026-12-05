import Mathlib

/-!
# x ∣ y² and y ∣ z² do not imply x ∣ z²

The question asks: let `x, y, z` be integers such that `x ∣ y²` and `y ∣ z²`; prove or disprove that `x ∣ z²`.
Formalized here as the disproof: the implication fails (for example `x = 16, y = 4, z = 2`).

Source: https://math.stackexchange.com/questions/4004210
-/

namespace OMA.S_mse_4004210

theorem main : ¬ ∀ x y z : ℤ, x ∣ y ^ 2 → y ∣ z ^ 2 → x ∣ z ^ 2 := by
  sorry

end OMA.S_mse_4004210
