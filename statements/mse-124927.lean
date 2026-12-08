import Mathlib

/-!
# The largest n for which n + 10 divides n³ + 100 is 890

The question: what is the largest positive `n` for which `n³ + 100` is divisible by `n + 10`? It is `890`. Since `n³ + 100 = (n + 10)(n² − 10n + 100) − 900`, `n + 10` divides `n³ + 100` exactly when it divides `900`, so `n + 10 ≤ 900`; and `n = 890` works.

Source: https://math.stackexchange.com/questions/124927
-/

namespace OMA.S_mse_124927

theorem main : 890 + 10 ∣ 890 ^ 3 + 100 ∧ ∀ n : ℕ, n + 10 ∣ n ^ 3 + 100 → n ≤ 890 := by
  sorry

end OMA.S_mse_124927
