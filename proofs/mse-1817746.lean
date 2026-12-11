import OMAStatements.S_mse_1817746
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1817746.main := by
  have prod : ∀ a b : ℝ, Real.cos a * Real.cos b = (Real.cos (a + b) + Real.cos (a - b)) / 2 := by
    intro a b
    rw [Real.cos_add, Real.cos_sub]
    ring
  have p1 := prod (Real.pi / 9) (2 * Real.pi / 9)
  have p2 := prod (Real.pi / 6) (Real.pi / 9)
  have p3 := prod (Real.pi / 18) (5 * Real.pi / 18)
  have p4 := prod (Real.pi / 18) (2 * Real.pi / 9)
  rw [show Real.pi / 9 + 2 * Real.pi / 9 = Real.pi / 3 by ring, Real.cos_pi_div_three,
    show Real.pi / 9 - 2 * Real.pi / 9 = -(Real.pi / 9) by ring, Real.cos_neg] at p1
  rw [show Real.pi / 6 + Real.pi / 9 = 5 * Real.pi / 18 by ring,
    show Real.pi / 6 - Real.pi / 9 = Real.pi / 18 by ring] at p2
  rw [show Real.pi / 18 + 5 * Real.pi / 18 = Real.pi / 3 by ring, Real.cos_pi_div_three,
    show Real.pi / 18 - 5 * Real.pi / 18 = -(2 * Real.pi / 9) by ring, Real.cos_neg] at p3
  rw [show Real.pi / 18 + 2 * Real.pi / 9 = 5 * Real.pi / 18 by ring,
    show Real.pi / 18 - 2 * Real.pi / 9 = -(Real.pi / 6) by ring, Real.cos_neg] at p4
  linear_combination Real.cos (Real.pi / 6) * p1 + (1 / 2) * p2 - Real.cos (Real.pi / 18) * p3 - (1 / 2) * p4
