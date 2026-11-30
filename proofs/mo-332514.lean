import OMAStatements.S_mo_332514

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ b
  constructor
  · intro f
    let w := exteriorPower.ιMulti R n b
    have hw : exteriorPower.ιMulti R n = b.det.smulRight w := by
      apply b.ext_alternating
      intro i hi
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
      change exteriorPower.ιMulti R n (b ∘ σ) = b.det.smulRight w (b ∘ σ)
      rw [AlternatingMap.map_perm, AlternatingMap.smulRight_apply,
        AlternatingMap.map_perm, Module.Basis.det_self]
      simp [w, Units.smul_def, Int.cast_smul_eq_zsmul]
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [hw, AlternatingMap.smulRight_apply, AlternatingMap.smulRight_apply,
      Module.Basis.det_comp, mul_smul]
  · intro S _ φ A
    exact Matrix.GeneralLinearGroup.map_det φ A
