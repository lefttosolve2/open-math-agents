import OMAStatements.S_mo_141322
import Mathlib.Tactic

namespace D8Tridiagonal
open OMA.S_mo_141322
lemma solution (a x : ℝ) :
    (Matrix.scalar (Fin 3) x-M 3 a).det=x^3-(a^2+a^4)*x ∧
    (Matrix.scalar (Fin 4) x-M 4 a).det=x^4-(a^2+2*a^4)*x^2+a^6 := by
  constructor <;>
    simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove,M,w,Matrix.scalar,Matrix.diagonal] <;> ring
end D8Tridiagonal


theorem OMA.solution : type_of% @OMA.S_mo_141322.main := D8Tridiagonal.solution
