import Mathlib

/-!
# 1 + 1/4 + ... + 1/n² < 2

The question asks for a proof that `1 + 1/4 + 1/9 + ... + 1/n² < 2` for every positive `n`.
Formalized here: for every natural `n`, `∑_{k=1}^{n+1} 1/k² < 2`.

Source: https://math.stackexchange.com/questions/37100
-/

namespace OMA.S_mse_37100

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (1 : ℚ) / ((i : ℚ) + 1) ^ 2 < 2 := by
  sorry

end OMA.S_mse_37100
