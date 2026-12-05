import Mathlib

/-!
# 2(√n − 1) < Σ_{i=1}^n 1/√i

The question asks to prove `2(√n − 1) < Σ_{i=1}^n 1/√i`. Stated for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1192428
-/

namespace OMA.S_mse_1192428

theorem main : ∀ n : ℕ, 1 ≤ n → 2 * (Real.sqrt n - 1) < ∑ i ∈ Finset.Icc (1 : ℕ) n, 1 / Real.sqrt i := by
  sorry

end OMA.S_mse_1192428
