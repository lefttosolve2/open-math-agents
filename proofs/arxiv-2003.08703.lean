import OMAStatements.S_arxiv_2003_08703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_08703.main := by
  intro R _ τ h h5
  have f20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have f21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have f22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have f30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have f31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have f32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_succ_row_zero]
    simp [OMA.S_arxiv_2003_08703.gram, Fin.sum_univ_succ, Matrix.det_fin_three, f20, f21, f22, f30, f31, f32]
    linear_combination (4*τ^2 - 4*τ - 8) * h
  · let P : Matrix (Fin 4) (Fin 4) R :=
      !![1, 0, 1 - τ, τ; 0, 0, -τ - 2, 2*τ - 1; 0, 1, τ, -2; 0, 0, 2*τ - 1, 0]
    refine ⟨P, ?_, ?_⟩
    · have hd : P.det = 5 := by
        rw [Matrix.det_succ_row_zero]
        simp [P, Fin.sum_univ_succ, Matrix.det_fin_three, f20, f21, f22, f30, f31, f32]
        linear_combination (4 : R) * h
      rw [hd]; exact h5
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, OMA.S_arxiv_2003_08703.gram, OMA.S_arxiv_2003_08703.blocks, Matrix.mul_apply,
          Fin.sum_univ_four]
      all_goals first
        | ring1
        | linear_combination (-1 : R) * h
        | linear_combination (-2 : R) * h
        | linear_combination (3 : R) * h
        | linear_combination (-4*τ - 6) * h
        | linear_combination (5*τ - 1) * h
