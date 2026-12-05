import Mathlib

/-!
# If a, b, c are in AP and a², b², c² in HP, then a = b = c or a, b, −c/2 are in GP

The question: if `a, b, c` are in arithmetic progression and `a², b², c²` in harmonic progression, prove that `a = b = c` or `a, b, −c/2` are in geometric progression. Stated for nonzero reals: AP as `2b = a + c`, HP as `2/b² = 1/a² + 1/c²`, GP as `b² = a·(−c/2)`. With `s = a + c`, `p = ac`, the conditions give `(s² − 4p)(s² + 2p) = 0`; the first factor gives `a = c`, the second `b² = −ac/2`.

Source: https://math.stackexchange.com/questions/1071661
-/

namespace OMA.S_mse_1071661

theorem main : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → 2 * b = a + c → 2 / b ^ 2 = 1 / a ^ 2 + 1 / c ^ 2 → (a = b ∧ b = c) ∨ b ^ 2 = a * (-c / 2) := by
  sorry

end OMA.S_mse_1071661
