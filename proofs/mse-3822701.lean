import OMAStatements.S_mse_3822701
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3822701.main := by
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · intro h
    have := h 1 (-a / 2)
    constructor <;> nlinarith [sq_nonneg (a - 6), sq_nonneg (a + 2)]
  · rintro ⟨h1, h2⟩ x y
    nlinarith [sq_nonneg (y + a * x / 2), mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a + 2) (by linarith : (0:ℝ) ≤ 6 - a)) (sq_nonneg x)]
