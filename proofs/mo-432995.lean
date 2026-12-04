import OMAStatements.S_mo_432995

-- Problem: mo-432995
-- Upstream: formal-conjectures statements/mo-432995.lean (declaration OMA.S_mo_432995.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Case split on the signs of x and y; omega closes every case.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  refine ⟨fun x y hd hne => ?_, by norm_num⟩
  rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases abs_cases y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    rw [hx1, hy1] <;> omega
