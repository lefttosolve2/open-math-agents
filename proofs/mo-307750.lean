import OMAStatements.S_mo_307750

-- Problem: mo-307750
-- Upstream: formal-conjectures statements/mo-307750.lean (declaration OMA.S_mo_307750.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. direct derivatives: (x+y-1)^2 has second derivative 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  refine ⟨by ring, ?_, by simp⟩
  have h1 : deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun x => 2 * (x + y - 1) := by
    funext x
    have h : HasDerivAt (fun x : ℝ => (x + y - 1) ^ 2) (2 * (x + y - 1)) x := by
      have := (((hasDerivAt_id x).add_const y).sub_const 1).pow 2
      exact this.congr_deriv (by simp)
    exact h.deriv
  rw [h1]
  have h2 : HasDerivAt (fun x : ℝ => 2 * (x + y - 1)) 2 (1 - y) := by
    have := (((hasDerivAt_id (1 - y)).add_const y).sub_const 1).const_mul 2
    exact this.congr_deriv (by simp)
  exact h2.deriv
