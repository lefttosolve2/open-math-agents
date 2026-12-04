import OMAStatements.S_mo_162066

-- Problem: mo-162066
-- Upstream: formal-conjectures statements/mo-162066.lean (declaration OMA.S_mo_162066.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. trace(AB) = trace(BA).
-/

theorem OMA.solution : type_of% @OMA.S_mo_162066.main := by
  rintro p q P Q ⟨A, B, rfl, rfl⟩
  exact Matrix.trace_mul_comm A B
