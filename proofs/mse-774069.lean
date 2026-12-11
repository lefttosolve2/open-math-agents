import OMAStatements.S_mse_774069
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_774069.main := by
  intro a b c hp hq hr x hx
  obtain ⟨hx1, hx2⟩ := hx
  have e : a * x ^ 2 + b * x + c = (a - b + c) * (x * (x - 1) / 2) + c * (1 - x ^ 2)
      + (a + b + c) * (x * (x + 1) / 2) := by ring
  rw [e]
  calc |(a - b + c) * (x * (x - 1) / 2) + c * (1 - x ^ 2) + (a + b + c) * (x * (x + 1) / 2)|
      ≤ |(a - b + c) * (x * (x - 1) / 2) + c * (1 - x ^ 2)| + |(a + b + c) * (x * (x + 1) / 2)| :=
        abs_add_le _ _
    _ ≤ |(a - b + c) * (x * (x - 1) / 2)| + |c * (1 - x ^ 2)| + |(a + b + c) * (x * (x + 1) / 2)| := by
        linarith [abs_add_le ((a - b + c) * (x * (x - 1) / 2)) (c * (1 - x ^ 2))]
    _ = |a - b + c| * |x * (x - 1) / 2| + |c| * |1 - x ^ 2| + |a + b + c| * |x * (x + 1) / 2| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ 1 * |x * (x - 1) / 2| + 1 * |1 - x ^ 2| + 1 * |x * (x + 1) / 2| := by gcongr
    _ = |x * (x - 1) / 2| + |1 - x ^ 2| + |x * (x + 1) / 2| := by ring
    _ ≤ 3 / 2 := by
        rcases le_total 0 x with h | h
        · rw [abs_of_nonpos (by nlinarith : x * (x - 1) / 2 ≤ 0),
            abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - x ^ 2),
            abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ x * (x + 1) / 2)]
          nlinarith [sq_nonneg (x - 1 / 2)]
        · rw [abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ x * (x - 1) / 2),
            abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - x ^ 2),
            abs_of_nonpos (by nlinarith : x * (x + 1) / 2 ≤ 0)]
          nlinarith [sq_nonneg (x + 1 / 2)]
