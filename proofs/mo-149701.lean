import OMAStatements.S_mo_149701

open OMA.S_mo_149701

private lemma lift_of_exact {R A B M : Type} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M] {C : Type} [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (φ : M →ₗ[R] B) (hzero : g.comp φ = 0) :
    ∃ ψ : M →ₗ[R] A, f.comp ψ = φ := by
  have hex : ∀ x : M, ∃ a : A, f a = φ x := fun x =>
    (hfg (φ x)).mp (by simpa using LinearMap.congr_fun hzero x)
  let fn : M → A := fun x => (hex x).choose
  have hfn : ∀ x : M, f (fn x) = φ x := fun x => (hex x).choose_spec
  refine ⟨{
    toFun := fn
    map_add' := fun x y => hf (by rw [map_add, hfn, hfn, hfn, map_add])
    map_smul' := fun r x => hf (by rw [map_smul, hfn, hfn, map_smul]; rfl)
  }, ?_⟩
  ext x
  exact hfn x

theorem OMA.solution : type_of% @OMA.S_mo_149701.main := by
  intro R A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _ f g k h γ β α hf hfg hk hkh hsq1 hsq2
  constructor
  · rintro ⟨s, t, hgs, hht, hcomp⟩
    refine ⟨⟨s, t, hgs, hht⟩, ?_⟩
    intro s₀ t₀ hgs₀ hht₀
    have hzero_σ : h.comp (β.comp s₀ - t₀.comp α) = 0 := by
      ext c
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.zero_apply]
      have h1 : h (β (s₀ c)) = α c := by
        have := LinearMap.congr_fun hsq2 (s₀ c)
        have h2 := LinearMap.congr_fun hgs₀ c
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this h2
        rw [this, h2]
      have h2 : h (t₀ (α c)) = α c := by
        simpa using LinearMap.congr_fun hht₀ (α c)
      rw [h1, h2, sub_self]
    obtain ⟨σ, hσ⟩ := lift_of_exact hk hkh (β.comp s₀ - t₀.comp α) hzero_σ
    have hzero_u : g.comp (s - s₀) = 0 := by
      ext c
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.zero_apply]
      have h1 : g (s c) = c := by simpa using LinearMap.congr_fun hgs c
      have h2 : g (s₀ c) = c := by simpa using LinearMap.congr_fun hgs₀ c
      rw [h1, h2, sub_self]
    obtain ⟨u, hu⟩ := lift_of_exact hf hfg (s - s₀) hzero_u
    have hzero_v : h.comp (t - t₀) = 0 := by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.zero_apply]
      have h1 : h (t x) = x := by simpa using LinearMap.congr_fun hht x
      have h2 : h (t₀ x) = x := by simpa using LinearMap.congr_fun hht₀ x
      rw [h1, h2, sub_self]
    obtain ⟨v, hv⟩ := lift_of_exact hk hkh (t - t₀) hzero_v
    refine ⟨σ, hσ, u, v, ?_⟩
    ext c
    apply hk
    have h1 := LinearMap.congr_fun hsq1 (u c)
    have h2 := LinearMap.congr_fun hu c
    have h3 := LinearMap.congr_fun hσ c
    have h4 := LinearMap.congr_fun hv (α c)
    have h5 := LinearMap.congr_fun hcomp c
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add] at h1 h2 h3 h4 h5 ⊢
    rw [← h1, h2, h3, h4, map_sub, h5]
    abel
  · rintro ⟨⟨s₀, t₀, hgs₀, hht₀⟩, hall⟩
    obtain ⟨σ, hσ, u, v, huv⟩ := hall s₀ t₀ hgs₀ hht₀
    refine ⟨s₀ + f.comp u, t₀ + k.comp v, ?_, ?_, ?_⟩
    · ext c
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.id_apply]
      have h1 : g (s₀ c) = c := by simpa using LinearMap.congr_fun hgs₀ c
      have h2 : g (f (u c)) = 0 := (hfg (f (u c))).mpr ⟨u c, rfl⟩
      rw [h1, h2, add_zero]
    · ext x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.id_apply]
      have h1 : h (t₀ x) = x := by simpa using LinearMap.congr_fun hht₀ x
      have h2 : h (k (v x)) = 0 := (hkh (k (v x))).mpr ⟨v x, rfl⟩
      rw [h1, h2, add_zero]
    · ext c
      have h1 := LinearMap.congr_fun hsq1 (u c)
      have h2 := LinearMap.congr_fun hσ c
      have h3 := LinearMap.congr_fun huv c
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add] at h1 h2 h3 ⊢
      have h4 : k (γ (u c)) + k (σ c) = k (v (α c)) := by
        rw [← map_add, h3]
      rw [h1]
      have h5 : β (s₀ c) = k (σ c) + t₀ (α c) := by
        rw [h2]; abel
      rw [h5]
      calc k (σ c) + t₀ (α c) + k (γ (u c))
          = t₀ (α c) + (k (γ (u c)) + k (σ c)) := by abel
        _ = t₀ (α c) + k (v (α c)) := by rw [h4]
