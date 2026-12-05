import OMAStatements.S_mo_431828

-- Problem: mo-431828
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hκ ht
  have hκ0 : 0 < κ := lt_of_lt_of_le hε hκ
  have hε' := hε.ne'
  have hpos : 0 < 1 + t * κ := by positivity
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => 1 + s * κ) κ t := (((hasDerivAt_id t).mul_const κ).const_add 1).congr_deriv (by simp)
    exact ((hasDerivAt_const t κ).div h1 hpos.ne').congr_deriv (by show _ = -(κ/(1+t*κ))^2; field_simp <;> ring)
  · show (t + 1/ε)⁻¹ ≤ κ/(1+t*κ)
    have e : (t + 1/ε)⁻¹ = ε/(t*ε+1) := by rw [show t + 1/ε = (t*ε+1)/ε by field_simp, inv_div]
    rw [e]
    first | rw [div_le_div_iff₀ (by positivity) hpos] | rw [div_le_div_iff (by positivity) hpos]
    nlinarith
