import OMAStatements.S_mo_218546

namespace OMA.P_mo_218546

theorem solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hne : 1 - z ≠ 0 := by
    intro h0
    have h1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, Complex.normSq_one] at hz
    linarith
  have hpos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hne
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  rw [Complex.normSq_apply] at hz
  have hnum2 :
      ((0 * (0 + z.im) + 1 * (1 + z.re)) * (1 - z.re) -
        (0 * (1 + z.re) - 1 * (0 + z.im)) * (0 - z.im)) = 1 - (z.re * z.re + z.im * z.im) := by
    ring
  rw [← sub_div, hnum2]
  exact div_pos (by linarith) hpos

end OMA.P_mo_218546

theorem OMA.solution : type_of% @OMA.S_mo_218546.main :=
  OMA.P_mo_218546.solution
