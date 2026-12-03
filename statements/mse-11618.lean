import Mathlib

/-!
# a^n - b^n = (a - b) Σ a^k b^(n-1-k)

The question asks for a proof of `a^n - b^n = (a-b) Σ_{k=0}^{n-1} a^k b^{n-1-k}`.
Formalized here: over the reals.

Source: https://math.stackexchange.com/questions/11618
-/

namespace OMA.S_mse_11618

theorem main : ∀ (a b : ℝ) (n : ℕ), a ^ n - b ^ n = (a - b) * Finset.sum (Finset.range n) (fun k : ℕ => a ^ k * b ^ (n - 1 - k)) := by
  sorry

end OMA.S_mse_11618
