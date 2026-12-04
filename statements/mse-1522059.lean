import Mathlib

/-!
# Σ_{k=1}^{2^n} 1/k ≥ 1 + n/2

The question asks to prove by induction that `Σ_{k=1}^{2^n} 1/k ≥ 1 + n/2`.
Formalized here for every natural `n`, with the sum written over `k ∈ range (2^n)` of `1/(k+1)`.

Source: https://math.stackexchange.com/questions/1522059
-/

namespace OMA.S_mse_1522059

theorem main : ∀ n : ℕ, 1 + (n : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ n), (1 : ℝ) / ((k : ℝ) + 1) := by
  sorry

end OMA.S_mse_1522059
