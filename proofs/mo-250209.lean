import OMAStatements.S_mo_250209

namespace OMA.P_mo_250209

open OMA.S_mo_250209
open scoped TensorProduct

theorem solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t
  dsimp only
  let _ : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  let bS : S ⊗[R] B := 1 ⊗ₜ[R] b
  let L : (S ⊗[R] B) →ₗ[S] (S ⊗[R] B) := Algebra.lmul S (S ⊗[R] B) bS
  -- Step 1: L.charpoly.eval t = LinearMap.det (Algebra.lmul S (S ⊗[R] B) (algebraMap S _ t - bS))!
  have heval : L.charpoly.eval t =
      LinearMap.det (Algebra.lmul S (S ⊗[R] B) (algebraMap S (S ⊗[R] B) t - bS)) := by
    rw [LinearMap.eval_charpoly]
    congr 1
    ext x
    simp [L, Algebra.smul_def]
  rw [heval]
  let u : S ⊗[R] B := algebraMap S (S ⊗[R] B) t - bS
  -- Step 2: IsUnit (LinearMap.det (lmul u)) ↔ IsUnit u!
  constructor
  · intro hdet
    -- Since det (lmul u) is a unit, lmul u is bijective (by LinearMap.isUnit_iff_isUnit_det / toMatrix)!
    let b_free := Module.Free.chooseBasis S (S ⊗[R] B)
    have hdet_mat : IsUnit (LinearMap.toMatrix b_free b_free (Algebra.lmul S (S ⊗[R] B) u)).det := by
      rwa [LinearMap.det_toMatrix]
    have hunit_mat : IsUnit (LinearMap.toMatrix b_free b_free (Algebra.lmul S (S ⊗[R] B) u)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hdet_mat
    obtain ⟨M, hM⟩ := hunit_mat
    let inv_lm : Module.End S (S ⊗[R] B) := (LinearMap.toMatrixAlgEquiv b_free).symm M⁻¹.val
    have hmul_eq : Algebra.lmul S (S ⊗[R] B) u * inv_lm = 1 := by
      apply (LinearMap.toMatrixAlgEquiv b_free).injective
      rw [map_mul, map_one, AlgEquiv.apply_symm_apply]
      change LinearMap.toMatrix b_free b_free (Algebra.lmul S (S ⊗[R] B) u) * M⁻¹.val = 1
      rw [← hM, Units.mul_inv]
    have hsurj : Function.Surjective (Algebra.lmul S (S ⊗[R] B) u) := fun y =>
      ⟨inv_lm y, LinearMap.congr_fun hmul_eq y⟩
    obtain ⟨v, hv⟩ := hsurj 1
    exact isUnit_iff_exists_inv.mpr ⟨v, hv⟩
  · intro hu
    obtain ⟨v, hv⟩ := hu
    let f : Module.End S (S ⊗[R] B) := Algebra.lmul S (S ⊗[R] B) u
    let g : Module.End S (S ⊗[R] B) := Algebra.lmul S (S ⊗[R] B) v⁻¹.val
    have hfg : f.comp g = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change u * (v⁻¹.val * x) = x
      dsimp only [u, bS]
      rw [← mul_assoc, ← hv, Units.mul_inv, one_mul]
    have hdet_mul : LinearMap.det f * LinearMap.det g = 1 := by
      rw [← LinearMap.det_comp, hfg, LinearMap.det_id]
    exact isUnit_iff_exists_inv.mpr ⟨LinearMap.det g, hdet_mul⟩

end OMA.P_mo_250209

theorem OMA.solution : type_of% @OMA.S_mo_250209.main :=
  OMA.P_mo_250209.solution
