import Mathlib

/-!
# 1 - 4 + 9 - ... + (-1)^(k+1) k² = (-1)^(k+1)(1 + 2 + ... + k)

The question: prove by induction `1 - 4 + 9 - ... + (-1)^(k+1) k² = (-1)^(k+1)(1 + 2 + ... + k)` for every natural `k`.

Source: https://math.stackexchange.com/questions/411302
-/

namespace OMA.S_mse_411302

theorem main : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (i + 1) * (i : ℤ) ^ 2 = (-1) ^ (k + 1) * ∑ i ∈ Finset.Icc 1 k, (i : ℤ) := by
  sorry

end OMA.S_mse_411302
