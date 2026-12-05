import OMAStatements.S_mo_218546
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hden : 0 < Complex.normSq (1 - z) := by
    rw [Complex.normSq_pos]
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz
    simp at hz
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ hden
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  rw [Complex.normSq_apply] at hz
  nlinarith
