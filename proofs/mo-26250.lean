import OMAStatements.S_mo_26250

-- Problem: How to determine kernels of maps between algebraic K_1-groups
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_26250.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  refine ⟨?_, ?_⟩
  · rw [h, inv_inv, pow_two]
  · have h2 := congrArg φ h
    simp only [map_mul, map_inv] at h2
    have h3 : φ a = (φ a)⁻¹ := by
      rw [← h2, mul_comm (φ t), mul_assoc, mul_inv_cancel, mul_one]
    have h4 := mul_inv_cancel (φ a)
    rw [← h3] at h4
    rw [pow_two, map_mul]
    exact h4
