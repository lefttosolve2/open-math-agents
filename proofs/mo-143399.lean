import OMAStatements.S_mo_143399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  let B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b :=
    { i := !![0, a; 1, 0]
      j := !![α, -(a * t); t, -α]
      k := !![a * t, -(a * α); α, -(a * t)]
      i_mul_i := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | ring1 | linear_combination hα
      i_mul_j := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_i := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring1 }
  have hinj : Function.Injective B.liftHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h00 := congrFun (congrFun hx 0) 0
    have h01 := congrFun (congrFun hx 0) 1
    have h10 := congrFun (congrFun hx 1) 0
    have h11 := congrFun (congrFun hx 1) 1
    simp [QuaternionAlgebra.Basis.lift, B, Matrix.algebraMap_matrix_apply] at h00 h01 h10 h11
    have e1 : (2 : K) * x.re = 0 := by linear_combination h00 + h11
    have e2 : 2 * a * x.imI = 0 := by linear_combination h01 + a * h10
    have e3 : 2 * a * b * x.imJ = 0 := by
      linear_combination a * α * (h00 - h11) - a * t * (a * h10 - h01) - 2 * a * x.imJ * hα
    have e4 : 2 * a * b * x.imK = 0 := by
      linear_combination α * (a * h10 - h01) - a * t * (h00 - h11) - 2 * a * x.imK * hα
    have hre : x.re = 0 := by simpa [h2] using e1
    have hI : x.imI = 0 := by simpa [h2, ha] using e2
    have hJ : x.imJ = 0 := by simpa [h2, ha, hb] using e3
    have hK : x.imK = 0 := by simpa [h2, ha, hb] using e4
    apply QuaternionAlgebra.ext <;> simp [*]
  have hdim : Module.finrank K (QuaternionAlgebra K a 0 b) =
      Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]; simp
  have hsurj : Function.Surjective B.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.liftHom.toLinearMap) hdim).mp hinj
  exact ⟨AlgEquiv.ofBijective B.liftHom ⟨hinj, hsurj⟩⟩
