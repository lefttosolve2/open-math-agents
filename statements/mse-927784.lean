import Mathlib

/-!
# If CD = −DC for odd-size matrices, then C or D is singular

The question: if `CD = −DC`, show that `C` or `D` has no inverse. The question gives no size; the claim fails for `2 × 2` matrices (for example `C = [[1,0],[0,−1]]`, `D = [[0,1],[1,0]]`), so the hypothesis that the size `n` is odd is added; matrices are real and "no inverse" is `det = 0`. Taking determinants, `det C det D = (−1)ⁿ det D det C = −det C det D`, so `det C det D = 0`.

Source: https://math.stackexchange.com/questions/927784
-/

namespace OMA.S_mse_927784

theorem main : ∀ (n : ℕ), Odd n → ∀ C D : Matrix (Fin n) (Fin n) ℝ, C * D = -(D * C) → C.det = 0 ∨ D.det = 0 := by
  sorry

end OMA.S_mse_927784
