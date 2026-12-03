import OMAStatements.S_mo_269421

-- Problem: actions of orientation-preserving maps on homology group
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_269421.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS269421

theorem RR : (Matrix.diagonal ![1,-1] : Matrix (Fin 2) (Fin 2) ℝ)
    * Matrix.diagonal ![1,-1] = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem SS : (Matrix.diagonal ![-1,1,1] : Matrix (Fin 3) (Fin 3) ℝ)
    * Matrix.diagonal ![-1,1,1] = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem dR : (Matrix.diagonal ![1,-1] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  simp [Matrix.det_diagonal, Fin.prod_univ_succ]

theorem dS : (Matrix.diagonal ![-1,1,1] : Matrix (Fin 3) (Fin 3) ℝ).det = -1 := by
  simp [Matrix.det_diagonal, Fin.prod_univ_succ]

end LTS269421

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  intro R S
  refine ⟨?_, ?_, LTS269421.RR, LTS269421.SS, LTS269421.dR, LTS269421.dS, ?_⟩
  · show (Matrix.diagonal ![1,-1] : Matrix (Fin 2) (Fin 2) ℝ).transpose
      * Matrix.diagonal ![1,-1] = 1
    rw [Matrix.diagonal_transpose]
    exact LTS269421.RR
  · show (Matrix.diagonal ![-1,1,1] : Matrix (Fin 3) (Fin 3) ℝ).transpose
      * Matrix.diagonal ![-1,1,1] = 1
    rw [Matrix.diagonal_transpose]
    exact LTS269421.SS
  · show (Matrix.diagonal ![1,-1] : Matrix (Fin 2) (Fin 2) ℝ).det
      * (Matrix.diagonal ![-1,1,1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1
    rw [LTS269421.dR, LTS269421.dS]
    norm_num
