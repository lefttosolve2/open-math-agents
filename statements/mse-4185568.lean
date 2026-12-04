import Mathlib

/-!
# The least n with 2000 ∣ n(n+1)(n+2)(n+3)(n+4) is 122

The question asks for the smallest positive integer `n` such that `2000 ∣ n(n+1)(n+2)(n+3)(n+4)`; the answer is `122`.
Formalized here as `IsLeast` over positive naturals.

Source: https://math.stackexchange.com/questions/4185568
-/

namespace OMA.S_mse_4185568

theorem main : IsLeast {n : ℕ | 0 < n ∧ 2000 ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4)} 122 := by
  sorry

end OMA.S_mse_4185568
