import Mathlib

/-!
# 1 + ω + ω² + ... + ω^(n-1) = 0 for ω = e^(2πi/n)

The question asks for a proof that the sum of the powers `ω^0, ..., ω^(n-1)` of `ω = e^(2πi/n)` is `0`.
Formalized here: for `n ≥ 2`.

Source: https://math.stackexchange.com/questions/3541949
-/

namespace OMA.S_mse_3541949

theorem main : ∀ n : ℕ, 1 < n → Finset.sum (Finset.range n) (fun k : ℕ => (Complex.exp (2 * Real.pi * Complex.I / n)) ^ k) = 0 := by
  sorry

end OMA.S_mse_3541949
