import Mathlib

/-!
# ∏_{k=1}^n (2k-1)/(2k) ≤ 1/√(3n+1)

The question asks to show by induction that `∏_{k=1}^{n} (2k-1)/(2k) ≤ 1/√(3n+1)`.
Formalized here over `ℝ` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1507754
-/

namespace OMA.S_mse_1507754

theorem main : ∀ n : ℕ, 1 ≤ n → ∏ k ∈ Finset.Icc 1 n, ((2 * (k : ℝ) - 1) / (2 * k)) ≤ 1 / Real.sqrt (3 * n + 1) := by
  sorry

end OMA.S_mse_1507754
