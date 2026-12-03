import Mathlib

/-!
# If a and b leave remainder 1 mod n then so does ab

The question asks to prove that if `a` and `b` each leave remainder `1` on division by `n`, then so does `a b`.
Formalized here: for natural numbers, `a % n = 1 → b % n = 1 → a * b % n = 1`.

Source: https://math.stackexchange.com/questions/2488097
-/

namespace OMA.S_mse_2488097

theorem main : ∀ a b n : ℕ, a % n = 1 → b % n = 1 → a * b % n = 1 := by
  sorry

end OMA.S_mse_2488097
