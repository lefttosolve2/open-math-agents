import OMAStatements.S_mo_441390

-- Problem: mo-441390
-- Upstream: formal-conjectures statements/mo-441390.lean (declaration OMA.S_mo_441390.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. tr(AB) + tr(AB^-1) = tr A tr B for det B = 1; tr(A^2) = tr(A)^2 - 2 det A; direct 2x2 computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h hA hB
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring
  · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; linear_combination (-2) * hA
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hB | ring
