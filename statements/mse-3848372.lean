import Mathlib

/-!
# Positive integer solutions of x^y + y^x = x + y

The question asks for all positive integers `x, y` with `x^y + y^x = x + y`.
The solutions are exactly the pairs where `x = 1` or `y = 1`.

Source: https://math.stackexchange.com/questions/3848372
-/

namespace OMA.S_mse_3848372

theorem main : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ p.2 + p.2 ^ p.1 = p.1 + p.2} = {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1 = 1 ∨ p.2 = 1)} := by
  sorry

end OMA.S_mse_3848372
