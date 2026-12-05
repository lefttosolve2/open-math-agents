import OMAStatements.S_mo_225392

-- Problem: mo-225392
-- Upstream: formal-conjectures statements/mo-225392.lean (declaration OMA.S_mo_225392.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Membership unfolds to the defining conditions; [[1,1],[0,1]] is upper but not lower; diag(t, 1/t) has det 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext m
    simp only [OMA.S_mo_225392.upper, OMA.S_mo_225392.lower, OMA.S_mo_225392.torus, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩⟩
  · intro h
    have h1 : (!![1, 1; 0, 1] : OMA.S_mo_225392.Mat) ∈ OMA.S_mo_225392.upper := by
      simp [OMA.S_mo_225392.upper, Matrix.det_fin_two]
    rw [h] at h1
    simp [OMA.S_mo_225392.lower] at h1
  · intro t ht
    simp [OMA.S_mo_225392.upper, OMA.S_mo_225392.lower, Matrix.det_fin_two, ht]
