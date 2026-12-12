import Mathlib

/-!
# 13 divides 4^(2n+1) + 3^(n+2)

The question asks to prove that for every `n ∈ ℕ` there is an integer `k` with `4^(2n+1) + 3^(n+2) = 13k`, i.e. `13 ∣ 4^(2n+1) + 3^(n+2)`.

Source: https://math.stackexchange.com/questions/640859
-/

namespace OMA.S_mse_640859

theorem main : ∀ n : ℕ, 13 ∣ 4 ^ (2 * n + 1) + 3 ^ (n + 2) := by
  sorry

end OMA.S_mse_640859
