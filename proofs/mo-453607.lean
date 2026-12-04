import OMAStatements.S_mo_453607

-- Problem: mo-453607
-- Upstream: formal-conjectures statements/mo-453607.lean (declaration OMA.S_mo_453607.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det = (i - 1) - i = -1, a unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have hd : (OMA.S_mo_453607.rays i).det = -1 := by
    rw [OMA.S_mo_453607.rays, Matrix.det_fin_two_of]
    ring
  exact ⟨hd, (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hd]; exact isUnit_one.neg)⟩
