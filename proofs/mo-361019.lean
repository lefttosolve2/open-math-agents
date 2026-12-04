import OMAStatements.S_mo_361019

-- Problem: Question about polynomials in $\mathbb{C}[x, y, z]$
-- Upstream: formal-conjectures statements/mo-361019.lean:0 (declaration OMA.S_mo_361019.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_361019 in
theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b
  refine ⟨_, _, rfl, rfl, ?_⟩
  unfold jacobian
  simp [MvPolynomial.pderiv_X]
  ring
