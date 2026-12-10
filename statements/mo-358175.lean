import Mathlib

namespace OMA.S_mo_358175

/-!
MathOverflow 358175: How to prove the determinant of a Hilbert-like matrix with parameter is non-zero
https://mathoverflow.net/questions/358175

For any positive non-integer real number `β` and any nonnegative integer `p`,
the `(p + 1) × (p + 1)` matrix with entries `1 / (β + i + 1)` in column `0`
and `1 / (i + j + 1)` in column `j ≥ 1` has nonzero determinant.
-/

theorem main :
    ∀ (p : ℕ) (β : ℝ), 0 < β → (∀ k : ℤ, β ≠ k) →
      (Matrix.of fun i j : Fin (p + 1) =>
        if j.val = 0 then (1 : ℝ) / (β + (i.val : ℝ) + 1)
        else (1 : ℝ) / ((i.val : ℝ) + (j.val : ℝ) + 1)).det ≠ 0 := by
  sorry

end OMA.S_mo_358175
