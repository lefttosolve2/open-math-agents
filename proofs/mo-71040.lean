import OMAStatements.S_mo_71040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_71040.main := by
  intro X Y _ _ _ _ _ _ f φ
  ext x
  rw [LinearMap.dualMap_apply]
  show φ (f x) =
    (InnerProductSpace.toDual ℝ X (f.adjoint ((InnerProductSpace.toDual ℝ Y).symm φ))) x
  rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    InnerProductSpace.toDual_symm_apply]
