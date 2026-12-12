import OMAStatements.S_mse_1921191
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1921191.main := by
  intro A
  have c3 : ∀ t : ℝ, Real.cos t ^ 3 = (Real.cos (3 * t) + 3 * Real.cos t) / 4 := by
    intro t
    rw [Real.cos_three_mul]
    ring
  rw [c3, c3, c3]
  have h1 : Real.cos (3 * (2 * Real.pi / 3 + A)) = Real.cos (3 * A) := by
    rw [show 3 * (2 * Real.pi / 3 + A) = 3 * A + 2 * Real.pi by ring]
    exact Real.cos_add_two_pi _
  have h2 : Real.cos (3 * (4 * Real.pi / 3 + A)) = Real.cos (3 * A) := by
    rw [show 3 * (4 * Real.pi / 3 + A) = 3 * A + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have a1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have a2 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have a3 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have a4 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have hs : Real.cos A + Real.cos (2 * Real.pi / 3 + A) + Real.cos (4 * Real.pi / 3 + A) = 0 := by
    rw [Real.cos_add, Real.cos_add, a1, a2, a3, a4]
    ring
  linear_combination (1 / 4) * h1 + (1 / 4) * h2 + (3 / 4) * hs
