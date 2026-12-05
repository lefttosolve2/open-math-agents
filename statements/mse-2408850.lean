import Mathlib

/-!
# 1 + 2 = 3, 4 + 5 + 6 = 7 + 8, ... holds for every row

The question asks to prove that the pattern `1+2 = 3`, `4+5+6 = 7+8`, `9+10+11+12 = 13+14+15`, … continues forever.
Formalized here for row `n`: `n² + (n²+1) + ⋯ + (n²+n) = (n²+n+1) + ⋯ + (n²+2n)` for every natural `n`.

Source: https://math.stackexchange.com/questions/2408850
-/

namespace OMA.S_mse_2408850

theorem main : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (n ^ 2 + k)) = ∑ k ∈ Finset.range n, (n ^ 2 + n + 1 + k) := by
  sorry

end OMA.S_mse_2408850
