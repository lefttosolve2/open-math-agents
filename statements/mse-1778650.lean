import Mathlib

/-!
# The least n with 3^8 | n! is 18

The question asks for the least positive integer `n` for which `n!` is divisible by `3^8`; the answer is `18`.
Formalized here as `IsLeast {n | 0 < n ∧ 3^8 ∣ n!} 18`.

Source: https://math.stackexchange.com/questions/1778650
-/

namespace OMA.S_mse_1778650

theorem main : IsLeast {n : ℕ | 0 < n ∧ 3 ^ 8 ∣ Nat.factorial n} 18 := by
  sorry

end OMA.S_mse_1778650
