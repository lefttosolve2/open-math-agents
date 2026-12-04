import OMAStatements.S_mo_218546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have h1z : (1 - z) ≠ 0 := by
    intro h
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz1] at hz
    simp at hz
  have hN : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
  have key : (Complex.I * (1 + z) / (1 - z)).im
      = (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
    rw [Complex.div_im, ← sub_div]
    have hnum : (Complex.I * (1 + z)).im * (1 - z).re - (Complex.I * (1 + z)).re * (1 - z).im
        = 1 - Complex.normSq z := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.normSq_apply]
      ring
    rw [hnum]
  rw [key]
  exact div_pos (by linarith) hN
