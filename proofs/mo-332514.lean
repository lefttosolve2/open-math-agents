import OMAStatements.S_mo_332514

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ b
  constructor
  · intro f
    have hsmul : ∀ w : Fin n → M,
        exteriorPower.ιMulti R n w = b.det w • exteriorPower.ιMulti R n b := by
      have heq : exteriorPower.ιMulti R n =
          b.det.smulRight (exteriorPower.ιMulti R n b) := by
        refine Module.Basis.ext_alternating b fun i hi => ?_
        let σ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
        change exteriorPower.ιMulti R n (b ∘ σ) =
          b.det (b ∘ σ) • exteriorPower.ιMulti R n b
        simp [AlternatingMap.map_perm, Module.Basis.det_self]
      intro w
      exact congrArg (fun g => g w) heq
    have hcomp : (exteriorPower.ιMulti R n).compLinearMap f =
        LinearMap.det f • exteriorPower.ιMulti R n := by
      refine Module.Basis.ext_alternating b fun i hi => ?_
      let σ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
      change exteriorPower.ιMulti R n (f ∘ b ∘ σ) =
        LinearMap.det f • exteriorPower.ιMulti R n (b ∘ σ)
      have h1 : exteriorPower.ιMulti R n (f ∘ b ∘ σ) =
          Equiv.Perm.sign σ • exteriorPower.ιMulti R n (f ∘ b) := by
        simpa [Function.comp_assoc] using
          (exteriorPower.ιMulti R n).map_perm (f ∘ b) σ
      have h2 : exteriorPower.ιMulti R n (b ∘ σ) =
          Equiv.Perm.sign σ • exteriorPower.ιMulti R n b :=
        (exteriorPower.ιMulti R n).map_perm b σ
      have hdet : b.det (f ∘ b) = LinearMap.det f := by
        rw [Module.Basis.det_apply, ← LinearMap.det_toMatrix b f]
        congr 1
        ext j k
        simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
      rw [h1, h2, hsmul (f ∘ b), hdet, smul_comm]
    rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span R n M)]
    rintro ⟨_, v, rfl⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    have hmap : exteriorPower.map n f (exteriorPower.ιMulti R n v) =
        exteriorPower.ιMulti R n (f ∘ v) :=
      exteriorPower.map_apply_ιMulti f v
    rw [hmap]
    exact congrArg (fun g => g v) hcomp
  · intro S _ φ A
    apply Units.ext
    change (Matrix.GeneralLinearGroup.map φ A).val.det = φ A.val.det
    simpa [Matrix.GeneralLinearGroup.map] using (RingHom.map_det φ A.val).symm
