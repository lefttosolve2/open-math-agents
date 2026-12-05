import OMAStatements.S_mo_441390

namespace OMA.P_mo_441390
open OMA.S_mo_441390

theorem solution : ∀ a b c d e f g h : ℝ, a*d-b*c=1 → e*h-f*g=1 →
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![e,f;g,h]
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := !![h,-f;-g,e]
  (A*B).trace + (A*Binv).trace = A.trace*B.trace ∧
  (A*A).trace = A.trace^2-2 ∧ B*Binv = 1 := by
  intro a b c d e f g h hA hB
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -2 * hA
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hB
    · ring
    · ring
    · linear_combination hB

end OMA.P_mo_441390

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := OMA.P_mo_441390.solution
