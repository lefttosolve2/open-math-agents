import Mathlib

/-!
# A prime p divides C(p,k) for 1 ≤ k ≤ p - 1

The question asks to prove that a prime `p` divides `C(p, k)` for `k ∈ {1, ..., p-1}`.
Formalized here: for a prime `p` and `0 < k < p`, `p ∣ p.choose k`.

Source: https://math.stackexchange.com/questions/328655
-/

namespace OMA.S_mse_328655

theorem main : ∀ p k : ℕ, p.Prime → 0 < k → k < p → p ∣ p.choose k := by
  sorry

end OMA.S_mse_328655
