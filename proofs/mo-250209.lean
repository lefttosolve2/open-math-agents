import OMAStatements.S_mo_250209
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t
  letI : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  let A := S ⊗[R] B
  let f := Algebra.lmul S (S ⊗[R] B)
  let d : S ⊗[R] B := algebraMap S (S ⊗[R] B) t - 1 ⊗ₜ[R] b
  dsimp
  rw [LinearMap.eval_charpoly]
  have eqn : f d = algebraMap S (Module.End S (S ⊗[R] B)) t - f (1 ⊗ₜ[R] b) := by rw [show d = _ from rfl, map_sub, f.commutes]
  change IsUnit (LinearMap.det (algebraMap S (Module.End S (S ⊗[R] B)) t - f (1 ⊗ₜ[R] b))) ↔ IsUnit d
  rw [← eqn]
  constructor
  · intro h
    let e := LinearMap.equivOfIsUnitDet h
    apply isUnit_iff_exists_inv.mpr
    refine ⟨e.symm 1, ?_⟩
    change f d (e.symm 1) = 1
    rw [← LinearMap.equivOfIsUnitDet_apply h]
    exact e.apply_symm_apply 1
  · intro h
    exact LinearMap.isUnit_det _ (h.map f)
