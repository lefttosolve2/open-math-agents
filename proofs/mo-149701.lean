import OMAStatements.S_mo_149701

theorem OMA.solution : type_of% @OMA.S_mo_149701.main := by
  intro R A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _ f g k h γ β α hf_inj hfg hk_inj hkh hβf hhβ
  have lift : ∀ {W X Y Z : Type} [AddCommGroup W] [Module R W]
      [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
      (i : X →ₗ[R] Y) (j : Y →ₗ[R] Z) (φ : W →ₗ[R] Y),
      Function.Injective i → Function.Exact i j → j.comp φ = 0 →
      ∃ ψ : W →ₗ[R] X, i.comp ψ = φ := by
    intro W X Y Z _ _ _ _ _ _ _ _ i j φ hi hex hcomp
    have hmem : ∀ w : W, ∃ x : X, i x = φ w := fun w =>
      (hex (φ w)).mp (by simpa using LinearMap.congr_fun hcomp w)
    choose ψ_fun hψ using hmem
    refine ⟨{
      toFun := ψ_fun
      map_add' := fun w₁ w₂ => hi (by rw [map_add, hψ, hψ, hψ, map_add])
      map_smul' := fun r w => hi (by simp [hψ])
    }, LinearMap.ext hψ⟩
  constructor
  · rintro ⟨s, t, hgs, hht, hcomm⟩
    refine ⟨⟨s, t, hgs, hht⟩, ?_⟩
    intro s₀ t₀ hgs₀ hht₀
    have hcomp_u : g.comp (s - s₀) = 0 := by
      rw [LinearMap.comp_sub, hgs, hgs₀, sub_self]
    obtain ⟨u, hu⟩ := lift f g (s - s₀) hf_inj hfg hcomp_u
    have hcomp_v : h.comp (t - t₀) = 0 := by
      rw [LinearMap.comp_sub, hht, hht₀, sub_self]
    obtain ⟨v, hv⟩ := lift k h (t - t₀) hk_inj hkh hcomp_v
    have hcomp_σ : h.comp (β.comp s₀ - t₀.comp α) = 0 := by
      rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, hhβ, LinearMap.comp_assoc, hgs₀,
        LinearMap.comp_id, ← LinearMap.comp_assoc, hht₀, LinearMap.id_comp, sub_self]
    obtain ⟨σ, hσ⟩ := lift k h (β.comp s₀ - t₀.comp α) hk_inj hkh hcomp_σ
    refine ⟨σ, hσ, u, v, ?_⟩
    ext c
    apply hk_inj
    have h1 := LinearMap.congr_fun hβf (u c)
    have h2 := LinearMap.congr_fun hu c
    have h3 := LinearMap.congr_fun hσ c
    have h4 := LinearMap.congr_fun hv (α c)
    have h5 := LinearMap.congr_fun hcomm c
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2 h3 h4 h5 ⊢
    rw [map_add, ← h1, h2, h3, h4]
    simp only [map_sub, h5]
    abel
  · rintro ⟨⟨s₀, t₀, hgs₀, hht₀⟩, hall⟩
    obtain ⟨σ, hσ, u, v, huv⟩ := hall s₀ t₀ hgs₀ hht₀
    refine ⟨s₀ + f.comp u, t₀ + k.comp v, ?_, ?_, ?_⟩
    · ext c
      have hgf : g (f (u c)) = 0 := (hfg (f (u c))).mpr ⟨u c, rfl⟩
      have h1 := LinearMap.congr_fun hgs₀ c
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h1 ⊢
      rw [map_add, h1, hgf, add_zero]
    · ext x
      have hhk : h (k (v x)) = 0 := (hkh (k (v x))).mpr ⟨v x, rfl⟩
      have h1 := LinearMap.congr_fun hht₀ x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h1 ⊢
      rw [map_add, h1, hhk, add_zero]
    · ext c
      have h1 := LinearMap.congr_fun hβf (u c)
      have h2 := LinearMap.congr_fun hσ c
      have h3 := LinearMap.congr_fun huv c
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2 h3 ⊢
      rw [map_add, h1, ← h3, map_add, h2]
      abel
