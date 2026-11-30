import OMAStatements.S_mo_217402

-- Problem: mo-217402
-- Upstream: formal-conjectures statements/mo-217402.lean (declaration OMA.S_mo_217402.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. q n is coprime to f and divisible by f.
-/

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn h
  exact (IsCoprime.mul_left hq hn).isUnit_of_dvd' ⟨m, by rw [h, mul_comm]⟩ dvd_rfl
