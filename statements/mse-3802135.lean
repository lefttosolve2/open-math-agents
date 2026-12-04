import Mathlib

/-!
# Every Pythagorean triple has a member divisible by 3

The question asks whether every Pythagorean triple has a number divisible by `3` (and for a geometric proof). The claim is true.
Formalized here for integers `a, b, c` with `a² + b² = c²`: `3` divides `a`, `b` or `c`.

Source: https://math.stackexchange.com/questions/3802135
-/

namespace OMA.S_mse_3802135

theorem main : ∀ a b c : ℤ, a ^ 2 + b ^ 2 = c ^ 2 → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c := by
  sorry

end OMA.S_mse_3802135
