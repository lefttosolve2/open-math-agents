import OMAStatements.S_mo_99173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99173.main := by
  intro F L E _ _ _ _ _ _ _ c
  let f : L →ₗ[F] L := (LinearMap.mul F L) (c : L)
  have h : (LinearMap.mul E (TensorProduct F E L)) (1 ⊗ₜ[F] (c : L)) =
      LinearMap.baseChange E f := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
        rw [map_add, map_add, hx, hy]
    | tmul x y =>
        simp [f, LinearMap.baseChange, LinearMap.mul_apply']
  change LinearMap.det ((LinearMap.mul E (TensorProduct F E L)) (1 ⊗ₜ[F] (c : L))) =
    algebraMap F E (LinearMap.det ((LinearMap.mul F L) (c : L)))
  rw [h, LinearMap.det_baseChange]
