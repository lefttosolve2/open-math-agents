import OMAStatements.S_mo_263974

-- Problem: mo-263974
-- Upstream: formal-conjectures statements/mo-263974.lean (declaration OMA.S_mo_263974.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Calculate the matrix products and determinants, then compare upper-right entries for injectivity.
-/

-- Agent: codex
-- Model: gpt-6.2

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  · simp [Matrix.det_fin_two_of]
  · constructor
    · intro h
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
    · rintro rfl
      rfl
