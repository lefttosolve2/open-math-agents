import OMAStatements.S_mo_283285
import Mathlib

open OMA.S_mo_283285

private def m (d u : ℝ) : Square 2 := !![d,u;u,d]

private theorem toe (d u : ℝ) : TridiagonalToeplitz (m d u) := by
  refine ⟨d,u,u,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem com (a b c d : ℝ) : Commute (m a b) (m c d) := by
  show m a b * m c d = m c d * m a b
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, m] <;> ring

private theorem detm (d u x : ℝ) : detAt (m d u) x = (x-d)^2-u^2 := by
  simp [detAt, Matrix.det_fin_two, m]
  ring

private def p (a b c d e f g h i : ℝ) := a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

private theorem detb (u x : ℝ) : detAt (block (m 1 0) (m 1 1) (m 2 u)) x =
    (x-1)*(x-2+u)*((x-1)*(x-2-u)+4) := by
  unfold detAt
  have he : x • (1 : Square 4) - block (m 1 0) (m 1 1) (m 2 u) =
      !![x-1,0,-1,-1;0,x-1,-1,-1;1,1,x-2,-u;1,1,-u,x-2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, block, Matrix.reindex_apply, Matrix.submatrix_apply, m, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks] <;>
      first | rfl | change -(-1:ℝ) = 1; norm_num
  rw [he, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1:ℝ)^0*(x-1)*p (x-1) (-1) (-1) 1 (x-2) (-u) 1 (-u) (x-2) +
    (-1)^1*0*p 0 (-1) (-1) 1 (x-2) (-u) 1 (-u) (x-2) +
    (-1)^2*(-1)*p 0 (x-1) (-1) 1 1 (-u) 1 1 (x-2) +
    (-1)^3*(-1)*p 0 (x-1) (-1) 1 1 (x-2) 1 1 (-u) = _
  unfold p
  ring

theorem OMA.solution : type_of% @OMA.S_mo_283285.main := by
  refine ⟨2,m 1 0,m 1 1,m 2 1,m 2 (-1),1,3,toe ..,toe ..,toe ..,toe ..,?_,com ..,com ..,com ..,com ..,com ..,?_,?_,?_,by norm_num⟩
  · norm_num [m, Matrix.det_fin_two]
  · intro x
    rw [detm, detm]
    ring
  · constructor
    · change detAt _ 1 = 0
      rw [detb]; norm_num
    · intro x hx
      change detAt _ x = 0 at hx
      rw [detb] at hx
      rcases mul_eq_zero.mp hx with h | h
      · rcases mul_eq_zero.mp h with h | h <;> linarith
      · nlinarith [sq_nonneg (x-2)]
  · constructor
    · change detAt _ 3 = 0
      rw [detb]; norm_num
    · intro x hx
      change detAt _ x = 0 at hx
      rw [detb] at hx
      rcases mul_eq_zero.mp hx with h | h
      · rcases mul_eq_zero.mp h with h | h <;> linarith
      · nlinarith [sq_nonneg (x-1)]
