import Mathlib

/-!
# A square that is also a cube is 0 or 1 mod 7

The question asks to prove that if `n = x^2 = y^3` then `n = 7k` or `n = 7k+1` for some integer `k`.
Formalized here for integers `n, x, y`, as `n % 7 = 0 ∨ n % 7 = 1`.

Source: https://math.stackexchange.com/questions/497626
-/

namespace OMA.S_mse_497626

theorem main : ∀ n x y : ℤ, n = x ^ 2 → n = y ^ 3 → n % 7 = 0 ∨ n % 7 = 1 := by
  sorry

end OMA.S_mse_497626
