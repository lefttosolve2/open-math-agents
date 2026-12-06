import OMAStatements.S_mse_1282737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1282737.main := by
  intro ε hε
  refine ⟨min 1 (ε / 5), lt_min one_pos (by linarith), fun x hx => ?_⟩
  have h1 : |x - 2| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - 2| < ε / 5 := lt_of_lt_of_le hx (min_le_right _ _)
  have h3 : |x + 2| < 5 := by
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith
  have h4 : x ^ 2 - 4 = (x - 2) * (x + 2) := by ring
  rw [h4, abs_mul]
  calc |x - 2| * |x + 2| ≤ |x - 2| * 5 := mul_le_mul_of_nonneg_left h3.le (abs_nonneg _)
    _ < ε / 5 * 5 := by linarith
    _ = ε := by ring
