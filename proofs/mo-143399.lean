import OMAStatements.S_mo_143399
import Mathlib

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ hc a b t s ha hb hs
  have h : b = s^2-a*t^2 := by rw [hs]; ring
  subst b
  let f (q : QuaternionAlgebra K a 0 (s^2-a*t^2)) : Matrix (Fin 2) (Fin 2) K := !![q.re+s*q.imJ+a*t*q.imK, a*(q.imI-t*q.imJ-s*q.imK); q.imI+t*q.imJ+s*q.imK, q.re-s*q.imJ-a*t*q.imK]
  let g (m : Matrix (Fin 2) (Fin 2) K) : QuaternionAlgebra K a 0 (s^2-a*t^2) :=
    let d := (m 0 0-m 1 1)/2
    let e := (m 1 0-m 0 1/a)/2
    ⟨(m 0 0+m 1 1)/2,(m 1 0+m 0 1/a)/2,(s*d-a*t*e)/(s^2-a*t^2),(s*e-t*d)/(s^2-a*t^2)⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, map_mul' := ?_, map_add' := ?_, commutes' := ?_ }⟩
  · intro q; apply QuaternionAlgebra.ext <;> simp [g,f] <;> field_simp <;> ring
    have hd : s^2-t^2*a ≠ 0 := by rwa [mul_comm (t^2) a]
    field_simp [hd] <;> ring
  · intro m; ext i j; fin_cases i <;> fin_cases j <;> simp [g,f] <;> field_simp <;> ring
  · intro p q; ext i j; fin_cases i <;> fin_cases j <;> simp [f,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  · intro p q; ext i j; fin_cases i <;> fin_cases j <;> simp [f] <;> ring
  · intro r; ext i j; fin_cases i <;> fin_cases j <;> simp [f,Algebra.algebraMap_eq_smul_one,Matrix.one_apply]
