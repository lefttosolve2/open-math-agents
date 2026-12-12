import Mathlib

/-!
# 4 + 9 + 14 + ... + (5n-1) = n(5n+3)/2

The question asks whether it is acceptable, in an induction proof of `4 + 9 + 14 + ... + (5n-1) = n(3+5n)/2`,
to add the next term to both sides.
Formalized here: the identity itself, as `2 * ∑_{i<n} (5 i + 4) = n (5 n + 3)`.

Source: https://math.stackexchange.com/questions/707374
-/

namespace OMA.S_mse_707374

theorem main : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (5 * i + 4) = n * (5 * n + 3) := by
  sorry

end OMA.S_mse_707374
