import Mathlib

/-!
# 15 ∣ 4^{2n+1} + 5^{2n+1} + 6^{2n+1}

The question: for all natural numbers `n`, prove by induction that `15 ∣ 4^{2n+1} + 5^{2n+1} + 6^{2n+1}`. The step: the next term equals `16` times the current one plus `15(3·5^{2n} + 8·6^{2n})`.

Source: https://math.stackexchange.com/questions/4699311
-/

namespace OMA.S_mse_4699311

theorem main : ∀ n : ℕ, 15 ∣ 4 ^ (2 * n + 1) + 5 ^ (2 * n + 1) + 6 ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_4699311
