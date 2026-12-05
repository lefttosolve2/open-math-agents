import OMAStatements.S_mo_410494

namespace OMA.P_mo_410494

theorem solution : type_of% @OMA.S_mo_410494.main := by
  intro u
  dsimp only
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have ha : 0 < 1 / Real.cosh u ^ 2 := by positivity
  have hr : 0 < 1 / Real.cosh u ^ 2 * Real.cosh u := by positivity
  have hid : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  refine ⟨ha, hr, ?_, ?_, ?_⟩
  · field_simp [hc.ne']
    nlinarith [hid]
  · field_simp [hc.ne']
  · have h1 : HasDerivAt (fun x : ℝ => x / (1 / Real.cosh u ^ 2)) (1 / (1 / Real.cosh u ^ 2))
        (1 / Real.cosh u ^ 2 * u) := (hasDerivAt_id _).div_const _
    have harg : 1 / Real.cosh u ^ 2 * u / (1 / Real.cosh u ^ 2) = u :=
      mul_div_cancel_left₀ u ha.ne'
    have h2 : HasDerivAt (fun x : ℝ => Real.cosh (x / (1 / Real.cosh u ^ 2)))
        (Real.sinh (1 / Real.cosh u ^ 2 * u / (1 / Real.cosh u ^ 2)) * (1 / (1 / Real.cosh u ^ 2)))
        (1 / Real.cosh u ^ 2 * u) := (Real.hasDerivAt_cosh _).comp _ h1
    rw [harg] at h2
    have h3 := h2.const_mul (1 / Real.cosh u ^ 2)
    rwa [show 1 / Real.cosh u ^ 2 * (Real.sinh u * (1 / (1 / Real.cosh u ^ 2))) = Real.sinh u by
      field_simp [ha.ne']] at h3

end OMA.P_mo_410494

theorem OMA.solution : type_of% @OMA.S_mo_410494.main :=
  OMA.P_mo_410494.solution
