import Mathlib

/-!
# f(mn) = f(m)f(n) - f(m+n) + 1001 when m or n is 1, f(1) = 2: f(9999) = 10008000

The question: `f` is defined on the integers, `f(1) = 2`, and `f(mn) = f(m)f(n) - f(m+n) + 1001` whenever `m = 1` or `n = 1`. Show `f(x) = f(x-1) + 1001` and find `f(9999)`. Answer: `f(9999) = 2 + 9998·1001 = 10008000`.

Source: https://math.stackexchange.com/questions/2931762
-/

namespace OMA.S_mse_2931762

theorem main : ∀ f : ℤ → ℤ, f 1 = 2 → (∀ m n : ℤ, (m = 1 ∨ n = 1) → f (m * n) = f m * f n - f (m + n) + 1001) → f 9999 = 10008000 := by
  sorry

end OMA.S_mse_2931762
