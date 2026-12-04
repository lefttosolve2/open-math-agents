import OMAStatements.S_mo_149701

private theorem factorThrough {R U V W X : Type} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (q : X →ₗ[R] V)
    (hf : Function.Injective f) (hex : Function.Exact f g) (hq : g.comp q = 0) :
    ∃ d : X →ₗ[R] U, f.comp d = q := by
  let q' : X →ₗ[R] LinearMap.range f := q.codRestrict (LinearMap.range f) fun x =>
    (hex (q x)).mp (by simpa using LinearMap.congr_fun hq x)
  let e := LinearEquiv.ofInjective f hf
  refine ⟨e.symm.toLinearMap.comp q', ?_⟩
  ext x
  exact congrArg Subtype.val (e.apply_symm_apply (q' x))

theorem OMA.solution : type_of% @OMA.S_mo_149701.main := by
  intro R A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _ f g k h γ β α hf hg hk hh hleft hright
  have hgf : g.comp f = 0 := hg.linearMap_comp_eq_zero
  have hhk : h.comp k = 0 := hh.linearMap_comp_eq_zero
  have obs (s₀ : C →ₗ[R] B) (t₀ : F →ₗ[R] E)
      (hs₀ : g.comp s₀ = LinearMap.id) (ht₀ : h.comp t₀ = LinearMap.id) :
      ∃ σ : C →ₗ[R] D, k.comp σ = β.comp s₀ - t₀.comp α := by
    apply factorThrough k h _ hk hh
    ext x
    have hx := LinearMap.congr_fun hright (s₀ x)
    have hsx := LinearMap.congr_fun hs₀ x
    have htx := LinearMap.congr_fun ht₀ (α x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hsx htx
    simp [hx, hsx, htx]
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    refine ⟨⟨s, t, hs, ht⟩, ?_⟩
    intro s₀ t₀ hs₀ ht₀
    obtain ⟨σ, hσ⟩ := obs s₀ t₀ hs₀ ht₀
    obtain ⟨u, hu⟩ := factorThrough f g (s - s₀) hf hg (by
      simp [LinearMap.comp_sub, hs, hs₀])
    obtain ⟨v, hv⟩ := factorThrough k h (t - t₀) hk hh (by
      simp [LinearMap.comp_sub, ht, ht₀])
    refine ⟨σ, hσ, u, v, ?_⟩
    ext x
    apply hk
    have hux := LinearMap.congr_fun hu x
    have hvx := LinearMap.congr_fun hv (α x)
    have hσx := LinearMap.congr_fun hσ x
    have hlx := LinearMap.congr_fun hleft (u x)
    have hstx := LinearMap.congr_fun hst x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hux hvx hσx hlx hstx
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, ← hlx, hux, map_sub,
      hstx, hσx, hvx]
    abel
  · rintro ⟨⟨s₀, t₀, hs₀, ht₀⟩, hsolve⟩
    obtain ⟨σ, hσ, u, v, huv⟩ := hsolve s₀ t₀ hs₀ ht₀
    refine ⟨s₀ + f.comp u, t₀ + k.comp v, ?_, ?_, ?_⟩
    · simp [LinearMap.comp_add, ← LinearMap.comp_assoc, hs₀, hgf]
    · simp [LinearMap.comp_add, ← LinearMap.comp_assoc, ht₀, hhk]
    · ext x
      have hσx := LinearMap.congr_fun hσ x
      have hlx := LinearMap.congr_fun hleft (u x)
      have hx := congrArg k (LinearMap.congr_fun huv x)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_add] at *
      rw [← hx, ← hlx, hσx]
      abel
