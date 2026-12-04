import Mathlib

/-!
# sum_(i=0)^(n-1) i/2^i = 2 - (n+1)/2^(n-1)

The question asks to prove by induction that `∑_{i=0}^{n-1} i/2^i = 2 - (n+1)/2^{n-1}` for all `n ≥ 1`.
Formalized here for natural `n ≥ 1`, in the rationals.

Source: https://math.stackexchange.com/questions/2000904
-/

namespace OMA.S_mse_2000904

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, (i : ℚ) / 2 ^ i = 2 - ((n : ℚ) + 1) / 2 ^ (n - 1) := by
  sorry

end OMA.S_mse_2000904
