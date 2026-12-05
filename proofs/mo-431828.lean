import OMAStatements.S_mo_431828

-- Problem: mo-431828
-- Upstream: formal-conjectures statements/mo-431828.lean (declaration OMA.S_mo_431828.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Quotient rule; 1/kappa <= 1/epsilon.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hεκ ht
  have hκ : 0 < κ := by linarith
  have hpos : 0 < 1 + t * κ := by positivity
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => 1 + s * κ) κ t := by
      simpa using ((hasDerivAt_id' t).mul_const κ).const_add 1
    have h2 := (hasDerivAt_const t κ).div h1 hpos.ne'
    refine h2.congr_deriv ?_
    simp only [OMA.S_mo_431828.parallel]
    first | (field_simp; ring) | field_simp
  · simp only [OMA.S_mo_431828.parallel]
    have hk : 1 ≤ κ * (1 / ε) := by rw [mul_one_div]; exact (one_le_div hε).mpr hεκ
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hpos]
    nlinarith [hk]
