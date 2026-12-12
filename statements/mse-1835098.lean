import Mathlib

/-!
# If a | b and b ≠ 0 then |a| ≤ |b|

The question asks for a proof that if `a ∣ b` and `b ≠ 0` then `|a| ≤ |b|`.
Formalized here: for integers `a b` with `a ∣ b` and `b ≠ 0`, `|a| ≤ |b|`.

Source: https://math.stackexchange.com/questions/1835098
-/

namespace OMA.S_mse_1835098

theorem main : ∀ a b : ℤ, a ∣ b → b ≠ 0 → |a| ≤ |b| := by
  sorry

end OMA.S_mse_1835098
