import Mathlib

/-!
# ∑_{i=1}^n 1/i! ≤ 2 − 1/2^{n−1}

The question asks to prove `∑_{i=1}^{n} 1/i! ≤ 2 − 1/2^{n−1}` for all `n ∈ ℕ`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1758250
-/

namespace OMA.S_mse_1758250

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (Nat.factorial i : ℝ) ≤ 2 - 1 / 2 ^ (n - 1) := by
  sorry

end OMA.S_mse_1758250
