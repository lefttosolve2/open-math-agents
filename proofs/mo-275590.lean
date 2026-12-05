import OMAStatements.S_mo_275590

-- Problem: mo-275590
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨by fun_prop, fun x y => ⟨?_, ?_⟩, fun x y r hr h => ?_⟩
  · simpa using ((hasDerivAt_id x).pow 2).add_const (y^2)
  · simpa using ((hasDerivAt_id y).pow 2).const_add (x^2)
  · by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    rw [hx, hy] at h
    nlinarith [pow_pos hr 2]
