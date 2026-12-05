import OMAStatements.S_arxiv_1809_08921

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ _ _ ρ τ _ _ _ _
  unfold OMA.S_arxiv_1809_08921.IsomorphicInD
  constructor
  · rintro ⟨f, f', u, u', hfLeft, hfRight, huLeft, huRight, hForward, _⟩
    let e : V ≃ₗᵢ[ℝ] W := LinearIsometryEquiv.ofLinearIsometry f f'.toLinearMap
      (LinearMap.ext hfRight) (LinearMap.ext hfLeft)
    let a : G ≃ₜ* H :=
      { toFun := u'
        invFun := u
        left_inv := huLeft
        right_inv := huRight
        map_mul' := map_mul u'
        continuous_toFun := u'.continuous_toFun
        continuous_invFun := u.continuous_toFun }
    refine ⟨a, e, ?_⟩
    intro g v
    change f (ρ g v) = τ (u' g) (f v)
    simpa only [huLeft g] using hForward (u' g) v
  · rintro ⟨u, f, hIntertwine⟩
    refine ⟨f.toLinearIsometry, f.symm.toLinearIsometry, (u.symm : H →ₜ* G), (u : G →ₜ* H),
      f.symm_apply_apply, f.apply_symm_apply, u.symm_apply_apply, u.apply_symm_apply, ?_, ?_⟩
    · intro h v
      change f (ρ (u.symm h) v) = τ h (f v)
      simpa only [u.apply_symm_apply] using hIntertwine (u.symm h) v
    · intro g w
      change f.symm (τ (u g) w) = ρ g (f.symm w)
      apply f.injective
      rw [f.apply_symm_apply, hIntertwine, f.apply_symm_apply]
