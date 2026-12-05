import OMAStatements.S_mo_89044

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  intro u
  have hcosh : ∀ x, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  have hd : ∀ x, HasDerivAt u (-(1 / Real.sqrt 2 * Real.sinh x) / Real.cosh x ^ 2) x := by
    intro x
    have h := (Real.hasDerivAt_cosh x).inv (hcosh x) |>.const_mul (1 / Real.sqrt 2)
    have hu : u = fun y => 1 / Real.sqrt 2 * (Real.cosh y)⁻¹ := by
      funext y; simp only [u]; ring
    rw [hu]
    refine h.congr_deriv ?_
    ring
  have hdu : deriv u = fun x => -(1 / Real.sqrt 2 * Real.sinh x) / Real.cosh x ^ 2 :=
    funext fun x => (hd x).deriv
  have hd2 : HasDerivAt (fun x => -(1 / Real.sqrt 2 * Real.sinh x) / Real.cosh x ^ 2)
      (-(1 / Real.sqrt 2)) 0 := by
    have h1 := ((Real.hasDerivAt_sinh 0).const_mul (1 / Real.sqrt 2)).neg.div
      ((Real.hasDerivAt_cosh 0).pow 2) (pow_ne_zero 2 (hcosh 0))
    refine h1.congr_deriv ?_
    simp
  rw [hdu, hd2.deriv]
  simp only [u, Real.cosh_zero]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  intro h
  field_simp at h
  nlinarith [h2, h2p]
