import OMAStatements.S_mo_66226

-- Problem: mo-66226
-- Upstream: formal-conjectures statements/mo-66226.lean (declaration OMA.S_mo_66226.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Try e0, e1, e2, e0 + e1, e0 + e2, e1 + e2, then (1, 1, 1), whose value is 0 when all six coefficients are 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_66226.main := by
  intro c
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 (c 0) with h0 | h0
  · exact ⟨![1, 0, 0], by decide, by simp [OMA.S_mo_66226.evalQuad, h0]⟩
  rcases h01 (c 1) with h1 | h1
  · exact ⟨![0, 1, 0], by decide, by simp [OMA.S_mo_66226.evalQuad, h1]⟩
  rcases h01 (c 2) with h2 | h2
  · exact ⟨![0, 0, 1], by decide, by simp [OMA.S_mo_66226.evalQuad, h2]⟩
  rcases h01 (c 3) with h3 | h3
  · exact ⟨![1, 1, 0], by decide, by simp [OMA.S_mo_66226.evalQuad, h0, h1, h3] <;> decide⟩
  rcases h01 (c 4) with h4 | h4
  · exact ⟨![1, 0, 1], by decide, by simp [OMA.S_mo_66226.evalQuad, h0, h2, h4] <;> decide⟩
  rcases h01 (c 5) with h5 | h5
  · exact ⟨![0, 1, 1], by decide, by simp [OMA.S_mo_66226.evalQuad, h1, h2, h5] <;> decide⟩
  · exact ⟨![1, 1, 1], by decide, by simp [OMA.S_mo_66226.evalQuad, h0, h1, h2, h3, h4, h5] <;> decide⟩
