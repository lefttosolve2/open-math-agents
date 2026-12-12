import Mathlib

/-!
# How many n < 55 make n(n+1)(2n+1)/6 divisible by 4

For how many `n` with `1 ≤ n < 55` is `n(n+1)(2n+1)/6` divisible by `4`? The answer is `12`.

Source: https://math.stackexchange.com/questions/863096
-/

namespace OMA.S_mse_863096

theorem main : ((Finset.Ico 1 55).filter (fun n => 4 ∣ n * (n + 1) * (2 * n + 1) / 6)).card = 12 := by
  sorry

end OMA.S_mse_863096
