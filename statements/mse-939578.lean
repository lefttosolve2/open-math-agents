import Mathlib

/-!
# √1 + √2 + ... + √n ≥ (2/3) n √n

The question asks to prove by induction that `√1 + √2 + ... + √n ≥ (2/3) n √n` for all positive integers `n`.
Formalized over the reals for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/939578
-/

namespace OMA.S_mse_939578

theorem main : ∀ n : ℕ, 1 ≤ n → 2 / 3 * (n : ℝ) * √(n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, √(k : ℝ) := by
  sorry

end OMA.S_mse_939578
