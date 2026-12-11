import OMAStatements.S_mse_4511708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4511708.main := by
  intro h
  have key := h (fun x => x + Real.sin (2 * Real.pi * x)) (fun x => by
    have e : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
    simp only [e, Real.sin_add_two_pi]
    have : Real.sin (2 * Real.pi * 1) = 0 := by
      rw [mul_one]; exact Real.sin_two_pi
    rw [this]; ring) (1 / 4) (1 / 4)
  have e1 : 2 * Real.pi * (1 / 4 + 1 / 4) = Real.pi := by ring
  have e2 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  simp only [e1, e2, Real.sin_pi, Real.sin_pi_div_two] at key
  norm_num at key
