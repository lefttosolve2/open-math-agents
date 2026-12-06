import Mathlib

/-!
# 2^{n+2} divides 3^{2ⁿ} − 1 but 2^{n+3} does not

The question: using induction, prove that for every integer `n ≥ 1`, `3^{2ⁿ} − 1` is divisible by `2^{n+2}` but not by `2^{n+3}`. By induction `3^{2ⁿ} = 1 + 2^{n+2} m` with `m` odd: squaring gives `3^{2ⁿ⁺¹} = 1 + 2^{n+3}(m + 2^{n+1} m²)`, and `m + 2^{n+1} m²` is odd.

Source: https://math.stackexchange.com/questions/2594371
-/

namespace OMA.S_mse_2594371

theorem main : ∀ n : ℕ, 1 ≤ n → 2 ^ (n + 2) ∣ 3 ^ (2 ^ n) - 1 ∧ ¬ 2 ^ (n + 3) ∣ 3 ^ (2 ^ n) - 1 := by
  sorry

end OMA.S_mse_2594371
