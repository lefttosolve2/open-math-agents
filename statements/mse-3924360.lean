import Mathlib

/-!
# 2·6·10···(4n-2) = (2n)!/n!

The question: prove by induction `2 × 6 × 10 × ... × (4n - 2) = (2n)!/n!`.

Source: https://math.stackexchange.com/questions/3924360
-/

namespace OMA.S_mse_3924360

theorem main : ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 n, (4 * k - 2) = Nat.factorial (2 * n) / Nat.factorial n := by
  sorry

end OMA.S_mse_3924360
