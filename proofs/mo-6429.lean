import OMAStatements.S_mo_6429

-- Problem: Asymptotically multiplicative functions and matrices
-- Upstream: formal-conjectures statements/mo-6429.lean:0 (declaration OMA.S_mo_6429.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Counterexample with `n = 2` and `f(z) = z`. For a `2 × 2` matrix `A = [[a, b], [c, d]]` the adjugate is
`[[d, -b], [-c, a]]`, so the diagonal conditions read `a d = f(1)² = 1` and `d a = f(2)² = 4`,
which is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_6429.main := by
  intro H
  obtain ⟨A, hA⟩ := H (fun z => z) 2
  have h00 := hA 0 0
  have h11 := hA 1 1
  simp [Matrix.adjugate_fin_two] at h00 h11
  rw [mul_comm] at h11
  rw [h00] at h11
  norm_num at h11
