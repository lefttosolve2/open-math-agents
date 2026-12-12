import Mathlib

/-!
# 3^(n+1) > n^4 for n ≠ 3, 4

The question asks to prove `3^{n+1} > n^4` for all natural numbers `n` with `n ≠ 3` and `n ≠ 4`.
Formalized here for every natural `n` (including `0`) other than `3` and `4`.

Source: https://math.stackexchange.com/questions/1435835
-/

namespace OMA.S_mse_1435835

theorem main : ∀ n : ℕ, n ≠ 3 → n ≠ 4 → n ^ 4 < 3 ^ (n + 1) := by
  sorry

end OMA.S_mse_1435835
