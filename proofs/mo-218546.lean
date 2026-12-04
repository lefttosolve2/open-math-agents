import OMAStatements.S_mo_218546

-- Problem: mo-218546
-- Upstream: formal-conjectures statements/mo-218546.lean (declaration OMA.S_mo_218546.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Im of the Cayley transform is (1 - |z|^2) / |1 - z|^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hv : Complex.normSq (1 - z) ≠ 0 := by
    intro h0
    rw [Complex.normSq_eq_zero, sub_eq_zero] at h0
    rw [← h0] at hz
    simp at hz
  have hpos : 0 < Complex.normSq (1 - z) := lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hv)
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
  rw [Complex.normSq_apply] at hz
  rw [← sub_div]
  apply div_pos _ hpos
  nlinarith
