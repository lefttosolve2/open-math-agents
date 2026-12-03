import OMAStatements.S_arxiv_1809_08921

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ _ _ ρ τ _ _ _ _
  constructor
  · rintro ⟨f, f', u, u', hf, hf', hu, hu', he, _⟩
    let F := LinearIsometryEquiv.ofSurjective f hf'.surjective
    let U : G ≃ₜ* H :=
      { toFun := u'
        invFun := u
        left_inv := hu
        right_inv := hu'
        map_mul' := map_mul u'
        continuous_toFun := u'.continuous
        continuous_invFun := u.continuous }
    refine ⟨U, F, fun g v => ?_⟩
    change f (ρ g v) = τ (u' g) (f v)
    simpa only [hu g] using he (u' g) v
  · rintro ⟨U, F, h⟩
    refine ⟨F.toLinearIsometry, F.symm.toLinearIsometry, ContinuousMonoidHom.toContinuousMonoidHom U.symm,
      ContinuousMonoidHom.toContinuousMonoidHom U, F.left_inv, F.right_inv, U.left_inv, U.right_inv, ?_, ?_⟩
    · intro k v
      change F (ρ (U.symm k) v) = τ k (F v)
      simpa only [U.apply_symm_apply] using h (U.symm k) v
    · intro g w
      change F.symm (τ (U g) w) = ρ g (F.symm w)
      apply F.injective
      rw [F.apply_symm_apply, h, F.apply_symm_apply]
