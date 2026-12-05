import Mathlib

/-!
# a = b + c makes a^4 + b^4 + c^4 twice a square

The question asks to prove that if `a = b + c` with `a, b, c ∈ ℕ`, then `a⁴ + b⁴ + c⁴` is twice the square of a positive integer.
Formalized here with `ℕ` read as the positive integers (`b, c > 0`): there is `m > 0` with `a⁴ + b⁴ + c⁴ = 2m²` (namely `m = b² + bc + c²`).

Source: https://math.stackexchange.com/questions/2985553
-/

namespace OMA.S_mse_2985553

theorem main : ∀ a b c : ℕ, 0 < b → 0 < c → a = b + c → ∃ m : ℕ, 0 < m ∧ a ^ 4 + b ^ 4 + c ^ 4 = 2 * m ^ 2 := by
  sorry

end OMA.S_mse_2985553
