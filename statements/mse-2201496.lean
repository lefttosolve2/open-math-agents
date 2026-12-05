import Mathlib

/-!
# 1/(a+b) + 1/(b+c) = 3/(a+b+c) ⟹ angle B = 60°

The question: in a triangle with sides `a, b, c` (side `b` opposite angle `B`), if `1/(a + b) + 1/(b + c) = 3/(a + b + c)`, prove that `∠B = 60°`. Formalized through the law of cosines: for positive `a, b, c`, `cos B = (a² + c² − b²)/(2ac) = 1/2`.

Source: https://math.stackexchange.com/questions/2201496
-/

namespace OMA.S_mse_2201496

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 1 / (a + b) + 1 / (b + c) = 3 / (a + b + c) → (a ^ 2 + c ^ 2 - b ^ 2) / (2 * a * c) = 1 / 2 := by
  sorry

end OMA.S_mse_2201496
