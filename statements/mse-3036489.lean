import Mathlib

/-!
# Σ_{i=0}^k Σ_{j=0}^l C(i+j, i) = C(k+l+2, k+1) - 1

The question asks to prove `Σ_{i=0}^{k} Σ_{j=0}^{l} C(i+j, i) = C(k+l+2, k+1) - 1` for `k, l ∈ ℕ`.
Formalized here over `ℕ` (the right side is at least `1`, so the subtraction is exact).

Source: https://math.stackexchange.com/questions/3036489
-/

namespace OMA.S_mse_3036489

theorem main : ∀ k l : ℕ, (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1), (i + j).choose i) = (k + l + 2).choose (k + 1) - 1 := by
  sorry

end OMA.S_mse_3036489
