import Mathlib

/-!
# If a + b = c + d then ab − cd divides cⁿ + dⁿ − aⁿ − bⁿ

The question asks: let `a < b < c` with `a + b = c + d` and `n ≥ 2`; explain why `(cⁿ − (aⁿ + bⁿ) + dⁿ)/(ab − cd)` is always an integer.
Formalized here as a divisibility for all integers `a`, `b`, `c`, `d` with `a + b = c + d` and every `n`; the order conditions are not needed.

Source: https://math.stackexchange.com/questions/1315778
-/

namespace OMA.S_mse_1315778

theorem main : ∀ (a b c d : ℤ) (n : ℕ), a + b = c + d → (a * b - c * d) ∣ c ^ n + d ^ n - (a ^ n + b ^ n) := by
  sorry

end OMA.S_mse_1315778
