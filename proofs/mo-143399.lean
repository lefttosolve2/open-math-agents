import OMAStatements.S_mo_143399
import Mathlib

/-!
Explicit splitting: `i ↦ [[0, a], [1, 0]]`, `j ↦ [[α, -t a], [t, -α]]` (built with
`QuaternionAlgebra.Basis.liftHom`); it is injective since `α² - a t² = b ≠ 0`, hence bijective
by comparing dimensions (both are `4`). Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_143399

open Matrix

variable {K : Type} [Field K]

/-- The quaternion basis in `M₂(K)`, with `b = α ^ 2 - a * t ^ 2`. -/
def B (a t α : K) : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 (α ^ 2 - a * t ^ 2) where
  i := !![0, a; 1, 0]
  j := !![α, -(t * a); t, -α]
  k := !![a * t, -(a * α); α, -(t * a)]
  i_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  i_mul_j := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  j_mul_i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem inj (a t α : K) (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : α ^ 2 - a * t ^ 2 ≠ 0) :
    Function.Injective (B a t α).liftHom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have e : ∀ i j, ((B a t α).liftHom x) i j = 0 := fun i j => by rw [hx]; rfl
  have E00 := e 0 0
  have E01 := e 0 1
  have E10 := e 1 0
  have E11 := e 1 1
  simp [QuaternionAlgebra.Basis.lift, B, Matrix.algebraMap_matrix_apply] at E00 E01 E10 E11
  have hJ : (2 * (α ^ 2 - a * t ^ 2)) * x.imJ = 0 := by
    linear_combination α * E00 - α * E11 - t * a * E10 + t * E01
  have hK : (2 * a * (α ^ 2 - a * t ^ 2)) * x.imK = 0 := by
    linear_combination α * a * E10 - α * E01 - a * t * E00 + a * t * E11
  have hre : 2 * x.re = 0 := by linear_combination E00 + E11
  have hI : (2 * a) * x.imI = 0 := by linear_combination a * E10 + E01
  simp only [mul_eq_zero, h2, ha, hb, false_or] at hJ hK hre hI
  ext <;> simp [hJ, hK, hre, hI]

end OMA.P_mo_143399

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  obtain rfl : b = α ^ 2 - a * t ^ 2 := by linear_combination -hα
  let φ := (OMA.P_mo_143399.B a t α).liftHom
  have hinj : Function.Injective φ := OMA.P_mo_143399.inj a t α h2 ha hb
  have hrank : Module.finrank K (QuaternionAlgebra K a 0 (α ^ 2 - a * t ^ 2)) =
      Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
    simp
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank (f := φ.toLinearMap)).mp hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
