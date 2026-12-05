import OMAStatements.S_mo_143399
import Mathlib
open OMA.S_mo_143399
namespace OMAAux_S_mo_143399

theorem main_aux :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ a b t α : K, a ≠ 0 → b ≠ 0 →
      α ^ 2 = a * t ^ 2 + b →
        Nonempty (QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)  := by
  intro K _ h2 a b t α ha hb h
  let I : Matrix (Fin 2) (Fin 2) K := !![0, a; 1, 0]
  let J : Matrix (Fin 2) (Fin 2) K := !![α, -(a * t); t, -α]
  let B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b :=
    { i := I
      j := J
      k := I * J
      i_mul_i := by
        ext r s
        fin_cases r <;> fin_cases s <;> simp [I, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      j_mul_j := by
        ext r s
        fin_cases r <;> fin_cases s <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
          first | ring1 | linear_combination h
      i_mul_j := rfl
      j_mul_i := by
        ext r s
        fin_cases r <;> fin_cases s <;> simp [I, J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  let f := B.liftHom
  have fv : ∀ q : QuaternionAlgebra K a 0 b, f q =
      !![q.re + q.imJ * α + q.imK * (a * t), q.imI * a - q.imJ * (a * t) - q.imK * (a * α);
         q.imI + q.imJ * t + q.imK * α, q.re - q.imJ * α - q.imK * (a * t)] := by
    intro q
    show algebraMap K (Matrix (Fin 2) (Fin 2) K) q.re + q.imI • I + q.imJ • J + q.imK • (I * J) = _
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [I, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] <;> ring
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun q hq => ?_
    rw [fv] at hq
    have e00 : q.re + q.imJ * α + q.imK * (a * t) = 0 := by simpa using congrFun (congrFun hq 0) 0
    have e01 : q.imI * a - q.imJ * (a * t) - q.imK * (a * α) = 0 := by simpa using congrFun (congrFun hq 0) 1
    have e10 : q.imI + q.imJ * t + q.imK * α = 0 := by simpa using congrFun (congrFun hq 1) 0
    have e11 : q.re - q.imJ * α - q.imK * (a * t) = 0 := by simpa using congrFun (congrFun hq 1) 1
    have re0 : q.re = 0 := by
      have : (2 : K) * q.re = 0 := by linear_combination e00 + e11
      exact (mul_eq_zero.mp this).resolve_left h2
    have i0 : q.imI = 0 := by
      have : (2 * a) * q.imI = 0 := by linear_combination e01 + a * e10
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 ha)
    have u : q.imJ * α + q.imK * (a * t) = 0 := by linear_combination e00 - re0
    have v : q.imJ * t + q.imK * α = 0 := by linear_combination e10 - i0
    have j0 : q.imJ = 0 := by
      have : b * q.imJ = 0 := by linear_combination α * u - (a * t) * v - q.imJ * h
      exact (mul_eq_zero.mp this).resolve_left hb
    have k0 : q.imK = 0 := by
      have : b * q.imK = 0 := by linear_combination α * v - t * u - q.imK * h
      exact (mul_eq_zero.mp this).resolve_left hb
    exact QuaternionAlgebra.ext re0 i0 j0 k0
  have dim : Module.finrank K (QuaternionAlgebra K a 0 b) = Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]
  have surj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).mp inj
  exact ⟨AlgEquiv.ofBijective f ⟨inj, surj⟩⟩
end OMAAux_S_mo_143399

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by exact @OMAAux_S_mo_143399.main_aux
