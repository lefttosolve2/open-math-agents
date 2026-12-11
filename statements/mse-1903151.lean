import Mathlib

/-!
# Half the sum and half the difference of two coprime numbers are coprime

The question: for two relatively prime numbers, half of their sum is relatively prime to half of their difference. Formalized over `ℤ`: the halves are named `s` and `d` through `a + b = 2s` and `a − b = 2d` (so the halves are integers, as the question presumes). Then `a = s + d` and `b = s − d`, and a Bézout relation `ua + vb = 1` becomes `(u + v)s + (u − v)d = 1`.

Source: https://math.stackexchange.com/questions/1903151
-/

namespace OMA.S_mse_1903151

theorem main : ∀ a b s d : ℤ, IsCoprime a b → a + b = 2 * s → a - b = 2 * d → IsCoprime s d := by
  sorry

end OMA.S_mse_1903151
