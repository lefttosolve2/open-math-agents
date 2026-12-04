import OMAStatements.S_mo_143399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  let I : Matrix (Fin 2) (Fin 2) K := !![0, a; 1, 0]
  let J : Matrix (Fin 2) (Fin 2) K := !![α, -a * t; t, -α]
  let B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b :=
    { i := I, j := J, k := I * J
      i_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [I, Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination hα | linear_combination -hα | ring
      i_mul_j := rfl
      j_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [I, J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  have hinj : Function.Injective B.liftHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e00 := congrFun (congrFun hx 0) 0
    have e01 := congrFun (congrFun hx 0) 1
    have e10 := congrFun (congrFun hx 1) 0
    have e11 := congrFun (congrFun hx 1) 1
    simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, B, I, J,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] at e00 e01 e10 e11
    have hr2 : 2 * x.re = 0 := by linear_combination e00 + e11
    have hr := (mul_eq_zero.mp hr2).resolve_left h2
    have hs : x.imI = 0 := by
      have : a * (2 * x.imI) = 0 := by linear_combination e01 + a * e10
      have := (mul_eq_zero.mp this).resolve_left ha
      have := (mul_eq_zero.mp this).resolve_left h2
      exact this
    have h12 : 2 * (x.imJ * α + x.imK * a * t) = 0 := by linear_combination e00 - e11
    have h1 := (mul_eq_zero.mp h12).resolve_left h2
    have h3 : x.imJ * t + x.imK * α = 0 := by linear_combination e10 - hs
    have hu : x.imJ * b = 0 := by linear_combination α * h1 - a * t * h3 - x.imJ * hα
    have hv : x.imK * b = 0 := by linear_combination -(t * h1) + α * h3 - x.imK * hα
    have hu' := (mul_eq_zero.mp hu).resolve_right hb
    have hv' := (mul_eq_zero.mp hv).resolve_right hb
    ext <;> simp [hr, hs, hu', hv']
  have hsurj : Function.Surjective B.liftHom.toLinearMap := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hinj
    · rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
      simp
  exact ⟨AlgEquiv.ofBijective B.liftHom ⟨hinj, hsurj⟩⟩
