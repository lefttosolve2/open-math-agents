import OMAStatements.S_mse_2941015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2941015.main := by
  rintro ⟨p, hp⟩
  have h1 := hp (Real.pi / 4)
  have h2 := hp (3 * Real.pi / 4)
  have e1 : Real.sin (3 * Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
  have e2 : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring]
    exact Real.sin_pi_div_two
  have e3 : Real.sin (2 * (3 * Real.pi / 4)) = -1 := by
    rw [show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [e1] at h2
  rw [e2] at h1
  rw [e3] at h2
  linarith
