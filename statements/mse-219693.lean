import Mathlib

/-!
# 1·2⋯k + ⋯ + n(n+1)⋯(n+k-1) = n(n+1)⋯(n+k)/(k+1)

The question asks to find and prove a closed formula for `1·2⋯k + 2·3⋯(k+1) + ⋯ + n(n+1)⋯(n+k-1)`.
Formalized here over `ℕ` with the division cleared: `(k + 1) · Σ_{j=1}^{n} j(j+1)⋯(j+k-1) = n(n+1)⋯(n+k)` for all naturals `n, k`.

Source: https://math.stackexchange.com/questions/219693
-/

namespace OMA.S_mse_219693

theorem main : ∀ n k : ℕ, (k + 1) * ∑ j ∈ Finset.Icc 1 n, ∏ i ∈ Finset.range k, (j + i) = ∏ i ∈ Finset.range (k + 1), (n + i) := by
  sorry

end OMA.S_mse_219693
