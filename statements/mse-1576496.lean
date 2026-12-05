import Mathlib

/-!
# How many n < 10^4 have 7 dividing 2^n - n²

The question asks how many positive integers `n < 10^4` have `2^n − n²` divisible by `7`.
Formalized here: the count is `2857`.

Source: https://math.stackexchange.com/questions/1576496
-/

namespace OMA.S_mse_1576496

theorem main : ((Finset.Ioo 0 10000).filter (fun n : ℕ => (7 : ℤ) ∣ 2 ^ n - (n : ℤ) ^ 2)).card = 2857 := by
  sorry

end OMA.S_mse_1576496
