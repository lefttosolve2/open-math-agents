import Mathlib

/-!
# ∑_{i=1}^{n+1} i·2^i = n·2^(n+2) + 2

The question: prove by induction `∑_{i=1}^{n+1} i·2^i = n·2^(n+2) + 2` for all `n ≥ 0`.

Source: https://math.stackexchange.com/questions/299174
-/

namespace OMA.S_mse_299174

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 (n + 1), i * 2 ^ i = n * 2 ^ (n + 2) + 2 := by
  sorry

end OMA.S_mse_299174
