import Mathlib

/-!
# (a³+b³+c³)(ab+bc+ca) ≥ 6abc(a²+b²+c²−ab−bc−ca)

The question: let `a, b, c` be positive numbers; show that `(a³ + b³ + c³)(ab + bc + ca) ≥ 6abc(a² + b² + c² − ab − bc − ca)`.

Source: https://math.stackexchange.com/questions/498517
-/

namespace OMA.S_mse_498517

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (a ^ 3 + b ^ 3 + c ^ 3) * (a * b + b * c + a * c) ≥ 6 * a * b * c * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - a * c) := by
  sorry

end OMA.S_mse_498517
