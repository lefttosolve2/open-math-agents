import OMAStatements.S_mo_332514

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  classical
  intro R _ n M _ _ b
  constructor
  · intro f
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, LinearMap.id_apply]
    apply (b.exteriorPower n).repr.injective
    ext s
    let coordinate := (b.exteriorPower n).coord s
    change coordinate (exteriorPower.ιMulti R n (f ∘ v)) =
      coordinate (LinearMap.det f • exteriorPower.ιMulti R n v)
    rw [map_smul]
    let volume := coordinate.compAlternatingMap (exteriorPower.ιMulti R n)
    change volume (f ∘ v) = LinearMap.det f • volume v
    have hvolume := volume.eq_smul_basis_det b
    have evaluate (w : Fin n → M) : volume w = volume b * b.det w :=
      DFunLike.congr_fun hvolume w
    rw [evaluate (f ∘ v), evaluate v, b.det_comp, smul_eq_mul]
    exact mul_left_comm _ _ _
  · intro S _ φ A
    exact Matrix.GeneralLinearGroup.map_det φ A
