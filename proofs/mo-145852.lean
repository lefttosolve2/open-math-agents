import OMAStatements.S_mo_145852

-- Problem: mo-145852
-- Upstream: formal-conjectures statements/mo-145852.lean (declaration OMA.S_mo_145852.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 1/(1/x) = x; 1 <= 1/x iff x <= 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  refine ⟨fun i => by rw [sub_add_cancel, one_div, inv_inv], ⟨fun h i => ?_, fun h i => ?_⟩⟩
  · have h1 := h i
    rw [sub_nonneg, le_div_iff₀ (hx i), one_mul] at h1
    exact h1
  · rw [sub_nonneg, le_div_iff₀ (hx i), one_mul]
    exact h i
