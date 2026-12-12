import OMAStatements.S_mse_1891212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1891212.main := by
  have key : ∀ x y : ℝ, 2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
    intro x y
    rw [Real.cos_sub, Real.cos_add]
    ring
  have h1 := key (3 * Real.pi / 10) (11 * Real.pi / 30)
  have h2 := key (4 * Real.pi / 15) (8 * Real.pi / 15)
  have h3 := key (Real.pi / 6) (Real.pi / 10)
  rw [show 3 * Real.pi / 10 - 11 * Real.pi / 30 = -(Real.pi / 15) by ring, Real.cos_neg,
    show 3 * Real.pi / 10 + 11 * Real.pi / 30 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three] at h1
  rw [show 4 * Real.pi / 15 - 8 * Real.pi / 15 = -(4 * Real.pi / 15) by ring, Real.cos_neg,
    show 4 * Real.pi / 15 + 8 * Real.pi / 15 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub] at h2
  rw [show Real.pi / 6 - Real.pi / 10 = Real.pi / 15 by ring,
    show Real.pi / 6 + Real.pi / 10 = 4 * Real.pi / 15 by ring, Real.sin_pi_div_six] at h3
  have h4 : Real.sin (Real.pi / 10) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_two_mul]
    congr 1
    ring
  rw [Real.cos_pi_div_five] at h2 h4
  have h6 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 2) * h1 - (1 / 2) * h2 - (1 / 2) * h3 + (1 / 2) * h4 + (1 / 16) * h6
