import OMAStatements.S_mo_143399
import Mathlib

namespace MO143399L

open Matrix

noncomputable def qb {K : Type} [Field K] (a b t α : K) (h : α ^ 2 = a * t ^ 2 + b) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b where
  i := !![0, a; 1, 0]
  j := !![α, -a * t; t, -α]
  k := !![0, a; 1, 0] * !![α, -a * t; t, -α]
  i_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h
  i_mul_j := rfl
  j_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end MO143399L

open MO143399L in
theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb h
  let q := qb a b t α h
  let φ := q.liftHom
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : q.lift x = 0 := hx
    have e00 := congrFun (congrFun hx' 0) 0
    have e01 := congrFun (congrFun hx' 0) 1
    have e10 := congrFun (congrFun hx' 1) 0
    have e11 := congrFun (congrFun hx' 1) 1
    simp [q, qb, QuaternionAlgebra.Basis.lift, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.algebraMap_matrix_apply] at e00 e01 e10 e11
    have hr : x.re = 0 := by
      have : (2:K) * x.re = 0 := by linear_combination e00 + e11
      exact (mul_eq_zero.mp this).resolve_left h2
    have hp : x.imI = 0 := by
      have h01 : a * (x.imI - x.imJ * t - x.imK * α) = 0 := by linear_combination e01
      have h01' := (mul_eq_zero.mp h01).resolve_left ha
      have : (2:K) * x.imI = 0 := by linear_combination h01' + e10
      exact (mul_eq_zero.mp this).resolve_left h2
    have hA : x.imJ * α + x.imK * (a * t) = 0 := by linear_combination e00 - hr
    have hB : x.imJ * t + x.imK * α = 0 := by linear_combination e10 - hp
    have hu : x.imJ = 0 := by
      have : x.imJ * b = 0 := by linear_combination α * hA - a * t * hB - x.imJ * h
      exact (mul_eq_zero.mp this).resolve_right hb
    have hv : x.imK = 0 := by
      have : x.imK * b = 0 := by linear_combination -t * hA + α * hB - x.imK * h
      exact (mul_eq_zero.mp this).resolve_right hb
    ext <;> simp [hr, hp, hu, hv]
  have hdim : Module.finrank K (QuaternionAlgebra K a 0 b) =
      Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
    simp
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := φ.toLinearMap)).mp hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
