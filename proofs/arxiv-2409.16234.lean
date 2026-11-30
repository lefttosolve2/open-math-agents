import OMAStatements.S_arxiv_2409_16234
import Mathlib

-- Example 2.1 of arXiv:2409.16234. Taking x = y = 1 gives 3 - c ≥ 0. Conversely, with u = x² y > 0
-- it suffices to treat c = 3, and 4x⁴ (x⁴y² + x² + y - 3x²y) equals
-- (2x⁴y + 1 - 3x²)² + (1 - x²)² (4x² - 1), which settles the case 4x² ≥ 1; otherwise 1 - 3x² > 0
-- and every term is positive.

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_16234.main := by
  intro c
  constructor
  · intro h
    have := h 1 1 one_pos one_pos
    linarith
  · intro hc x y hx hy
    have hu : 0 < x ^ 2 * y := by positivity
    have key : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 + y - 3 * x ^ 2 * y := by
      by_cases h4 : 1 ≤ 4 * x ^ 2
      · have hx4 : 0 < 4 * x ^ 4 := by positivity
        have e : 4 * x ^ 4 * (x ^ 4 * y ^ 2 + x ^ 2 + y - 3 * x ^ 2 * y) =
            (2 * x ^ 4 * y + 1 - 3 * x ^ 2) ^ 2 + (1 - x ^ 2) ^ 2 * (4 * x ^ 2 - 1) := by ring
        have h2 : 0 ≤ (1 - x ^ 2) ^ 2 * (4 * x ^ 2 - 1) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        have h3 : 0 ≤ 4 * x ^ 4 * (x ^ 4 * y ^ 2 + x ^ 2 + y - 3 * x ^ 2 * y) := by
          rw [e]; positivity
        exact le_of_mul_le_mul_left (by simpa using h3) hx4
      · rw [not_le] at h4
        have h5 : 0 ≤ (1 - 3 * x ^ 2) * y := mul_nonneg (by linarith) hy.le
        have h6 : 0 ≤ x ^ 4 * y ^ 2 := by positivity
        nlinarith [sq_nonneg x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hu.le]
