import Mathlib

/-!
# Σ_{i=1}^n i² 2^i = n² 2^(n+1) - n 2^(n+2) + 3 · 2^(n+1) - 6

The question asks to prove by induction on `n ≥ 0` that `Σ_{i=1}^n i² 2^i = n² 2^(n+1) - n 2^(n+2) + 3 · 2^(n+1) - 6`. Formalized over `ℤ`.

Source: https://math.stackexchange.com/questions/912801
-/

namespace OMA.S_mse_912801

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℤ) ^ 2 * 2 ^ i = (n : ℤ) ^ 2 * 2 ^ (n + 1) - (n : ℤ) * 2 ^ (n + 2) + 3 * 2 ^ (n + 1) - 6 := by
  sorry

end OMA.S_mse_912801
