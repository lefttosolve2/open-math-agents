import OMAStatements.S_mo_143399
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

-- i ↦ I = [[0, a], [1, 0]], j ↦ J = [[α, -at], [t, -α]]: I² = a, J² = α² - at² = b, JI = -IJ.
-- The induced algebra map is injective (the images of 1, i, j, k are independent since
-- 2ab ≠ 0), and both sides have dimension 4.

namespace OMA.P143399

open Matrix

variable {K : Type} [Field K]

def I (a : K) : Matrix (Fin 2) (Fin 2) K := !![0, a; 1, 0]
def J (a t α : K) : Matrix (Fin 2) (Fin 2) K := !![α, -(a * t); t, -α]

def basis (a b t α : K) (hα : α ^ 2 = a * t ^ 2 + b) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b where
  i := I a
  j := J a t α
  k := I a * J a t α
  i_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I, Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hα | ring
  i_mul_j := rfl
  j_mul_i := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I, J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end OMA.P143399

open OMA.P143399 in
theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  set φ := (basis a b t α hα).liftHom with hφ
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : ∀ i j : Fin 2, (φ x) i j = 0 := fun i j => by rw [hx]; rfl
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    have e11 := e 1 1
    simp [hφ, QuaternionAlgebra.Basis.lift, basis, I, J, Matrix.mul_apply, Fin.sum_univ_two,
      Algebra.algebraMap_eq_smul_one] at e00 e01 e10 e11
    have r0 : (2 : K) * x.re = 0 := by linear_combination e00 + e11
    have hre : x.re = 0 := (mul_eq_zero.1 r0).resolve_left h2
    have p1 : x.imI - x.imJ * t - x.imK * α = 0 := by
      have : a * (x.imI - x.imJ * t - x.imK * α) = 0 := by linear_combination e01
      exact (mul_eq_zero.1 this).resolve_left ha
    have r1 : (2 : K) * x.imI = 0 := by linear_combination p1 + e10
    have hI : x.imI = 0 := (mul_eq_zero.1 r1).resolve_left h2
    have q1 : x.imJ * t + x.imK * α = 0 := by linear_combination e10 - hI
    have r2 : (2 : K) * (x.imJ * α + x.imK * a * t) = 0 := by linear_combination e00 - e11 - 0 * hre
    have q2 : x.imJ * α + x.imK * a * t = 0 := (mul_eq_zero.1 r2).resolve_left h2
    have hJ : x.imJ = 0 := by
      have : x.imJ * b = 0 := by linear_combination α * q2 - a * t * q1 - x.imJ * hα
      exact (mul_eq_zero.1 this).resolve_right hb
    have hK : x.imK = 0 := by
      have : x.imK * b = 0 := by linear_combination α * q1 - t * q2 - x.imK * hα
      exact (mul_eq_zero.1 this).resolve_right hb
    ext <;> simp [hre, hI, hJ, hK]
  have hdim : Module.finrank K (QuaternionAlgebra K a 0 b) =
      Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
    simp
  have surj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := φ.toLinearMap)).1 inj
  exact ⟨AlgEquiv.ofBijective φ ⟨inj, surj⟩⟩
