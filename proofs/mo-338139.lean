import OMAStatements.S_mo_338139
import Mathlib

open Polynomial

noncomputable def OMA.L1 : Matrix (Fin 4) (Fin 4) ℤ[X] :=
  !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]

noncomputable def OMA.L2 : Matrix (Fin 4) (Fin 4) ℤ[X] :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0]

noncomputable def OMA.fmap : (ℤ[X] × ℤ[X]) →ₗ[ℤ[X]] Matrix (Fin 4) (Fin 4) ℤ[X] :=
  (LinearMap.fst ℤ[X] ℤ[X] ℤ[X]).smulRight OMA.L1 + (LinearMap.snd ℤ[X] ℤ[X] ℤ[X]).smulRight OMA.L2

theorem OMA.fmap_sq (v : ℤ[X] × ℤ[X]) : OMA.fmap v * OMA.fmap v = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.fmap, OMA.L1, OMA.L2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338139.main) := by
  intro h
  obtain ⟨D, h1, -, -, h4⟩ := h ℤ ℤ[X] (ℤ[X] × ℤ[X])
    (Polynomial.mkDerivation ℤ ((1, 0) : ℤ[X] × ℤ[X]))
  have ha : algebraMap ℤ[X] (ExteriorAlgebra ℤ[X] (ℤ[X] × ℤ[X])) X ∈
      (LinearMap.range (ExteriorAlgebra.ι ℤ[X] : (ℤ[X] × ℤ[X]) →ₗ[ℤ[X]] ExteriorAlgebra ℤ[X] (ℤ[X] × ℤ[X]))) ^ 0 := by
    rw [pow_zero]; exact Submodule.algebraMap_mem _
  have hx : ExteriorAlgebra.ι ℤ[X] ((0, 1) : ℤ[X] × ℤ[X]) ∈
      (LinearMap.range (ExteriorAlgebra.ι ℤ[X] : (ℤ[X] × ℤ[X]) →ₗ[ℤ[X]] ExteriorAlgebra ℤ[X] (ℤ[X] × ℤ[X]))) ^ 1 := by
    rw [pow_one]; exact LinearMap.mem_range_self _ _
  have e1 := h4 1 0 _ _ hx ha
  have e2 := h4 0 1 _ _ ha hx
  have hDa := h1 X
  rw [Polynomial.mkDerivation_X] at hDa
  rw [hDa] at e1 e2
  rw [Algebra.commutes] at e2
  rw [e1, ← Algebra.commutes] at e2
  simp only [mul_zero, zero_mul, pow_zero, one_smul] at e2
  rw [add_comm (ExteriorAlgebra.ι ℤ[X] ((1, 0) : ℤ[X] × ℤ[X]) * _)] at e2
  have e3 := add_left_cancel e2
  have key := ExteriorAlgebra.ι_add_mul_swap (R := ℤ[X]) ((1, 0) : ℤ[X] × ℤ[X]) ((0, 1) : ℤ[X] × ℤ[X])
  rw [← e3] at key
  have k2 := congrArg (ExteriorAlgebra.lift ℤ[X] ⟨OMA.fmap, OMA.fmap_sq⟩) key
  simp only [map_add, map_mul, ExteriorAlgebra.lift_ι_apply, map_zero] at k2
  have k3 := congrArg (fun M => M 3 0) k2
  simp [OMA.fmap, OMA.L1, OMA.L2, Matrix.mul_apply, Fin.sum_univ_four] at k3
