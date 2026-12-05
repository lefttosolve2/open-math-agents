import OMAStatements.S_mo_439826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  constructor
  · intro v h01 h23
    have h : 2 * (v 0 * v 1 + v 2 * v 3) = 4 * ((v 0)^2 - (v 2)^2) := by
      rw [h01, h23]
      ring
    rw [h]
    intro heq
    have : (4 : ℤ) ∣ (-2 : ℤ) := by
      use (-(1 : ℤ) / 2)
      omega
    norm_num at this
  · intro m hm v h1 h3
    constructor
    · apply (mul_left_cancel₀ hm)
      calc
        m * v 1 = 2 * (m * v 0) := h1
        _ = m * (2 * v 0) := by ring
    · apply (mul_left_cancel₀ hm)
      calc
        m * v 3 = -2 * (m * v 2) := h3
        _ = m * (-2 * v 2) := by ring
