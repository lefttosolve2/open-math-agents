import OMAStatements.S_arxiv_2003_08703

-- Problem: arxiv-2003.08703
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_08703.main := by
  intro R _ τ hτ h5
  have s12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have s22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have s32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  have hdetG : (OMA.S_arxiv_2003_08703.gram τ).det = 1 := by
    simp [OMA.S_arxiv_2003_08703.gram, Matrix.det_succ_row_zero, Fin.sum_univ_succ, s12, s22, s32]
    grind
  refine ⟨hdetG, !![-2, -τ, 0, 0; 0, -1, -2, τ; τ, τ, -1 + τ, -1 + τ; 1 - τ, -1 + τ, 0, 0], ?_, ?_⟩
  · have hdetP : (!![-2, -τ, 0, 0; 0, -1, -2, τ; τ, τ, -1 + τ, -1 + τ; 1 - τ, -1 + τ, 0, 0] :
        Matrix (Fin 4) (Fin 4) R).det = 5 ∨
        (!![-2, -τ, 0, 0; 0, -1, -2, τ; τ, τ, -1 + τ, -1 + τ; 1 - τ, -1 + τ, 0, 0] :
        Matrix (Fin 4) (Fin 4) R).det = -5 := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, s12, s22]
      grind
    rcases hdetP with h | h
    · rw [h]
      exact h5
    · rw [h]
      exact h5.neg
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_arxiv_2003_08703.gram, OMA.S_arxiv_2003_08703.blocks, Matrix.mul_apply, Fin.sum_univ_four] <;> grind
