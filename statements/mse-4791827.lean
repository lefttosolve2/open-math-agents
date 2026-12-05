import Mathlib

/-!
# a² + ab + bc + ca < 0 ⟹ a² < b² + c², and b² + c² + ab + bc + ca < 0 ⟹ a² > b² + c²

The question asks, for real numbers `a, b, c`: (a) if `a² + ab + bc + ca < 0`, show that `a² < b² + c²`; (b) if `b² + c² + ab + bc + ca < 0`, show that `a² > b² + c²`.

Source: https://math.stackexchange.com/questions/4791827
-/

namespace OMA.S_mse_4791827

theorem main : ∀ a b c : ℝ, (a ^ 2 + a * b + b * c + c * a < 0 → a ^ 2 < b ^ 2 + c ^ 2) ∧ (b ^ 2 + c ^ 2 + a * b + b * c + c * a < 0 → a ^ 2 > b ^ 2 + c ^ 2) := by
  sorry

end OMA.S_mse_4791827
