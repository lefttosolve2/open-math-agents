import Mathlib

/-!
# 2^k + 1 is a perfect square only for k = 3

The question asks to prove that `2^k + 1` is a perfect square only for `k = 3`. Formalized for natural `k`, as an equivalence. If `2^k + 1 = (s + 1)^2` then `s(s + 2) = 2^k`, so `s` and `s + 2` are powers of `2`, forcing `s = 2`.

Source: https://math.stackexchange.com/questions/1433530
-/

namespace OMA.S_mse_1433530

theorem main : ∀ k : ℕ, IsSquare (2 ^ k + 1) ↔ k = 3 := by
  sorry

end OMA.S_mse_1433530
