import Mathlib

/-!
# 46410 divides n^30 - n^14 - n^18 + n^2

The question asks to prove that `n^30 - n^14 - n^18 + n^2` is divisible by `46410` for every positive integer `n`. Formalized for every integer `n`; `46410 = 2·3·5·7·13·17`.

Source: https://math.stackexchange.com/questions/2384312
-/

namespace OMA.S_mse_2384312

theorem main : ∀ n : ℤ, (46410 : ℤ) ∣ n ^ 30 - n ^ 14 - n ^ 18 + n ^ 2 := by
  sorry

end OMA.S_mse_2384312
