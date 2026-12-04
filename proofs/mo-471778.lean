import OMAStatements.S_mo_471778
import Mathlib

/-!
Proof for mo-471778. The matrices I = [[0, a], [1, 0]], J = [[p, -a r], [r, -p]] and K = I J satisfy
I^2 = a, J^2 = p^2 - a r^2 = b, J I = -K, so they form a quaternion basis and give an algebra map
(a, b)_F -> Mat_2(F). Its kernel is zero by a direct computation (2 != 0, a != 0, b != 0), and both
sides have dimension 4, so it is bijective.
-/

namespace OMA.P_mo_471778

section main_part

variable {F : Type*} [Field F] (a b p r : F)

/-- The quaternion basis in the 2 x 2 matrices. -/
def qb (hb : p ^ 2 - a * r ^ 2 = b) : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) F) a 0 b where
  i := !![0, a; 1, 0]
  j := !![p, -(a * r); r, -p]
  k := !![a * r, -(a * p); p, -(a * r)]
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← hb] <;> ring
  i_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem qb_apply (hb : p ^ 2 - a * r ^ 2 = b) (x : QuaternionAlgebra F a 0 b) :
    (qb a b p r hb).liftHom x =
      !![x.re + x.imJ * p + x.imK * (a * r), x.imI * a - x.imJ * (a * r) - x.imK * (a * p);
        x.imI + x.imJ * r + x.imK * p, x.re - x.imJ * p - x.imK * (a * r)] := by
  rw [QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qb, Matrix.algebraMap_matrix_apply] <;> ring

theorem qb_inj (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hb0 : b ≠ 0) (hb : p ^ 2 - a * r ^ 2 = b) :
    Function.Injective (qb a b p r hb).liftHom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [qb_apply] at hx
  have e00 := congrFun (congrFun hx 0) 0
  have e01 := congrFun (congrFun hx 0) 1
  have e10 := congrFun (congrFun hx 1) 0
  have e11 := congrFun (congrFun hx 1) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.zero_apply] at e00 e01 e10 e11
  have hx0 : x.re = 0 := by
    have : 2 * x.re = 0 := by linear_combination e00 + e11
    exact (mul_eq_zero.mp this).resolve_left h2
  have hu : x.imJ * p + x.imK * (a * r) = 0 := by
    have : 2 * (x.imJ * p + x.imK * (a * r)) = 0 := by linear_combination e00 - e11
    exact (mul_eq_zero.mp this).resolve_left h2
  have e01' : x.imI - x.imJ * r - x.imK * p = 0 := by
    have : a * (x.imI - x.imJ * r - x.imK * p) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp this).resolve_left ha
  have hx1 : x.imI = 0 := by
    have : 2 * x.imI = 0 := by linear_combination e01' + e10
    exact (mul_eq_zero.mp this).resolve_left h2
  have hv : x.imJ * r + x.imK * p = 0 := by linear_combination e10 - hx1
  have hx2 : x.imJ = 0 := by
    have : b * x.imJ = 0 := by linear_combination (-hb) * x.imJ + p * hu - a * r * hv
    exact (mul_eq_zero.mp this).resolve_left hb0
  have hx3 : x.imK = 0 := by
    have : b * x.imK = 0 := by linear_combination (-hb) * x.imK + p * hv - r * hu
    exact (mul_eq_zero.mp this).resolve_left hb0
  exact QuaternionAlgebra.ext hx0 hx1 hx2 hx3

end main_part

end OMA.P_mo_471778

open OMA.P_mo_471778 in
theorem OMA.solution : type_of% @OMA.S_mo_471778.main := by
  intro F _ a b p r h2 ha hb0 hb
  have hinj := qb_inj a b p r h2 ha hb0 hb
  have hsurj : Function.Surjective (qb a b p r hb).liftHom := by
    have H : Module.finrank F (QuaternionAlgebra F a 0 b) =
        Module.finrank F (Matrix (Fin 2) (Fin 2) F) := by
      rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank H
      (f := (qb a b p r hb).liftHom.toLinearMap)).mp hinj
  have hbij : Function.Bijective (qb a b p r hb).liftHom := ⟨hinj, hsurj⟩
  refine ⟨AlgEquiv.ofBijective (qb a b p r hb).liftHom hbij, ?_, ?_⟩
  · show (qb a b p r hb).liftHom _ = _
    rw [qb_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · show (qb a b p r hb).liftHom _ = _
    rw [qb_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
