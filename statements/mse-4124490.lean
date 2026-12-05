import Mathlib

/-!
# 6 divides m^(2n+1) - m

The question asks to prove that for `m, n ∈ ℕ`, `m^(2n+1) - m` is divisible by `6`. Formalized for integer `m` (which covers natural `m`) and natural `n`.

Source: https://math.stackexchange.com/questions/4124490
-/

namespace OMA.S_mse_4124490

theorem main : ∀ (m : ℤ) (n : ℕ), (6 : ℤ) ∣ m ^ (2 * n + 1) - m := by
  sorry

end OMA.S_mse_4124490
