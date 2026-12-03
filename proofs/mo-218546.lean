import OMAStatements.S_mo_218546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  rw [mul_div_assoc, Complex.I_mul_im, Complex.div_re]
  have hz1 : (1 - z) ≠ 0 := by
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz
    simp at hz
  have hpos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 hz1
  rw [← add_div]
  apply div_pos _ hpos
  rw [Complex.normSq_apply] at hz
  simp
  nlinarith
