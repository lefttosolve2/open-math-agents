import Mathlib

/-!
# (a² + b² + c²)(b² + c² + d²) = (ab + bc + cd)² iff a, b, c, d are in geometric progression

The question: if the reals `a, b, c, d` are in geometric progression, show `(a² + b² + c²)(b² + c² + d²) = (ab + bc + cd)²`, and prove the converse. "Geometric progression" is read in the product form `b² = ac`, `c² = bd`, `bc = ad` (the ratios `b/a = c/b = d/c` with denominators cleared, which also covers zero terms). By Lagrange's identity the difference of the two sides is `(ac − b²)² + (ad − bc)² + (bd − c²)²`.

Source: https://math.stackexchange.com/questions/3749855
-/

namespace OMA.S_mse_3749855

theorem main : ∀ a b c d : ℝ, (a ^ 2 + b ^ 2 + c ^ 2) * (b ^ 2 + c ^ 2 + d ^ 2) = (a * b + b * c + c * d) ^ 2 ↔ (b ^ 2 = a * c ∧ c ^ 2 = b * d ∧ b * c = a * d) := by
  sorry

end OMA.S_mse_3749855
