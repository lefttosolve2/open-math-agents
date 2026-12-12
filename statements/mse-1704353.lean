import Mathlib

/-!
# Infinitely many n make 4n^2 + 1 divisible by both 13 and 5

The question asks to prove that there are infinitely many integers `n` such that `4n^2 + 1` is divisible by both `13` and `5`. Shown here for natural `n` (which gives infinitely many integers), using `n = 65t + 4`.

Source: https://math.stackexchange.com/questions/1704353
-/

namespace OMA.S_mse_1704353

theorem main : Set.Infinite {n : ℕ | 13 ∣ 4 * n ^ 2 + 1 ∧ 5 ∣ 4 * n ^ 2 + 1} := by
  sorry

end OMA.S_mse_1704353
