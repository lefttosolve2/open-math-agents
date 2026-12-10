import OMAStatements.S_mo_450034

open OMA.S_mo_450034 Bundle

theorem OMA.solution : type_of% @OMA.S_mo_450034.main := by
  intro G _ _ _ H hsec F E _ _ _ _ hproj hinc A hA1 hAmul hAcont hAlin
  generalize ho : ((1 : G) : G ⧸ H) = o
  have smul_o : ∀ g : G, g • o = ((g : G) : G ⧸ H) := by
    intro g
    rw [← ho]
    simp [MulAction.Quotient.smul_mk]
  have proj_A : ∀ g (e : TotalSpace F E), (A g e).proj = g • e.proj := by
    intro g e
    obtain ⟨L, hL⟩ := hAlin g e.proj
    exact congrArg TotalSpace.proj (hL e.snd)
  have fib : ∀ e : TotalSpace F E, e.proj = o → ∃ w : E o, e = ⟨o, w⟩ := by
    rintro ⟨x, v⟩ h
    have h' : x = o := h
    subst h'
    exact ⟨v, rfl⟩
  have hH : ∀ h : H, (h : G) • o = o := by
    intro h
    rw [smul_o, ← ho]
    exact QuotientGroup.eq.mpr (by rw [mul_one]; exact H.inv_mem h.2)
  have key : ∀ y (hy : y = o) (L : E o →ₗ[ℝ] E y),
      ∃ L' : E o →ₗ[ℝ] E o, ∀ v, (⟨y, L v⟩ : TotalSpace F E) = ⟨o, L' v⟩ := by
    intro y hy L
    subst hy
    exact ⟨L, fun _ => rfl⟩
  have hρ : ∀ h : H, ∃ L : E o →ₗ[ℝ] E o, ∀ v, A h ⟨o, v⟩ = ⟨o, L v⟩ := by
    intro h
    obtain ⟨L, hL⟩ := hAlin h o
    obtain ⟨L', hL'⟩ := key _ (hH h) L
    exact ⟨L', fun v => by rw [hL, hL']⟩
  choose ρf hρf using hρ
  have inj_o : Function.Injective (fun v : E o => (⟨o, v⟩ : TotalSpace F E)) :=
    TotalSpace.mk_injective o
  let ρ : H →* Module.End ℝ (E o) :=
    { toFun := ρf
      map_one' := by
        apply LinearMap.ext
        intro v
        apply inj_o
        have h1 := hρf 1 v
        rw [Subgroup.coe_one, hA1] at h1
        exact h1.symm
      map_mul' := by
        intro h h'
        apply LinearMap.ext
        intro v
        apply inj_o
        have h1 := hρf (h * h') v
        rw [Subgroup.coe_mul, hAmul, hρf h' v, hρf h (ρf h' v)] at h1
        exact h1.symm }
  have hρ' : ∀ (h : H) v, A h ⟨o, v⟩ = ⟨o, ρ h v⟩ := hρf
  -- the map on pairs
  let P : G × E o → TotalSpace F E := fun p => A p.1 ⟨o, p.2⟩
  have hPres : ∀ p q, AssocRel H ρ p q → P p = P q := by
    rintro p q ⟨h, h1, h2⟩
    show A p.1 ⟨o, p.2⟩ = A q.1 ⟨o, q.2⟩
    rw [h2, ← hρ' h, ← hAmul, h1]
  have hPcont : Continuous P := by
    have hc : Continuous (fun v : E o => (⟨o, v⟩ : TotalSpace F E)) := (hinc o).continuous
    exact hAcont.comp (continuous_fst.prodMk (hc.comp continuous_snd))
  let Φ0 : Quot (AssocRel H ρ) → TotalSpace F E := Quot.lift P hPres
  have hΦ0 : Continuous Φ0 := continuous_quot_lift hPres hPcont
  have hsurj : Function.Surjective Φ0 := by
    intro e
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective e.proj
    have h1 : (A g⁻¹ e).proj = o := by
      rw [proj_A, ← hg, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel, ho]
    obtain ⟨w, hw⟩ := fib _ h1
    refine ⟨Quot.mk _ (g, w), ?_⟩
    show A g ⟨o, w⟩ = e
    rw [← hw, ← hAmul, mul_inv_cancel, hA1]
  have hinj : Function.Injective Φ0 := by
    intro a b hab
    induction a using Quot.ind with
    | _ p =>
    induction b using Quot.ind with
    | _ q =>
    obtain ⟨g, v⟩ := p
    obtain ⟨g', v'⟩ := q
    have h0 : A g ⟨o, v⟩ = A g' ⟨o, v'⟩ := hab
    have h2 : (⟨o, v⟩ : TotalSpace F E) = A (g⁻¹ * g') ⟨o, v'⟩ := by
      rw [hAmul, ← h0, ← hAmul, inv_mul_cancel, hA1]
    have h3 : ((g⁻¹ * g' : G) : G ⧸ H) = o := by
      have h4 := proj_A (g⁻¹ * g') ⟨o, v'⟩
      rw [← h2, smul_o] at h4
      exact h4.symm
    have hmem : g⁻¹ * g' ∈ H := by
      have h5 : ((1 : G) : G ⧸ H) = ((g⁻¹ * g' : G) : G ⧸ H) := by rw [ho, h3]
      have h6 := QuotientGroup.eq.mp h5
      simpa using h6
    refine Quot.sound ⟨⟨g⁻¹ * g', hmem⟩, ?_, ?_⟩
    · show g' = g * (g⁻¹ * g')
      simp
    · apply inj_o
      show (⟨o, v⟩ : TotalSpace F E) = ⟨o, ρ ⟨g⁻¹ * g', hmem⟩ v'⟩
      rw [h2]
      exact hρ' ⟨g⁻¹ * g', hmem⟩ v'
  have hc2 : Continuous (Equiv.ofBijective Φ0 ⟨hinj, hsurj⟩).symm := by
    classical
    rw [continuous_iff_continuousAt]
    intro e0
    obtain ⟨U, hU, s, hs, hsU⟩ := hsec e0.proj
    let τ : TotalSpace F E → G × E o := fun e => (s e.proj,
      if h : ∃ v : E o, A (s e.proj)⁻¹ e = ⟨o, v⟩ then h.choose else 0)
    have hτ_spec : ∀ e : TotalSpace F E, e.proj ∈ U → A (s e.proj)⁻¹ e = ⟨o, (τ e).2⟩ := by
      intro e he
      have h1 : (A (s e.proj)⁻¹ e).proj = o := by
        have hs' : ((s e.proj : G) : G ⧸ H) = e.proj := hsU _ he
        rw [proj_A]
        calc (s e.proj)⁻¹ • e.proj = (s e.proj)⁻¹ • ((s e.proj : G) : G ⧸ H) := by rw [hs']
          _ = o := by rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel, ho]
      have h2 : ∃ v : E o, A (s e.proj)⁻¹ e = ⟨o, v⟩ := by
        obtain ⟨w, hw⟩ := fib _ h1
        exact ⟨w, hw⟩
      show A (s e.proj)⁻¹ e = ⟨o, if h : ∃ v : E o, A (s e.proj)⁻¹ e = ⟨o, v⟩ then h.choose else 0⟩
      rw [dif_pos h2]
      exact h2.choose_spec
    have hpre : {e : TotalSpace F E | e.proj ∈ U} ∈ nhds e0 := hproj.continuousAt.preimage_mem_nhds hU
    have hev : ∀ᶠ e in nhds e0,
        Quot.mk (AssocRel H ρ) (τ e) = (Equiv.ofBijective Φ0 ⟨hinj, hsurj⟩).symm e := by
      filter_upwards [hpre] with e he
      rw [Equiv.eq_symm_apply]
      show A (s e.proj) ⟨o, (τ e).2⟩ = e
      rw [← hτ_spec e he, ← hAmul, mul_inv_cancel, hA1]
    refine ContinuousAt.congr ?_ hev
    have hsc : ContinuousAt (fun e : TotalSpace F E => s e.proj) e0 :=
      (hs.continuousAt hU).comp hproj.continuousAt
    have hτc : ContinuousAt τ e0 := by
      refine ContinuousAt.prodMk hsc ?_
      rw [(hinc o).continuousAt_iff]
      have hev2 : (fun e : TotalSpace F E => A (s e.proj)⁻¹ e) =ᶠ[nhds e0]
          ((fun v : E o => (⟨o, v⟩ : TotalSpace F E)) ∘ fun e => (τ e).2) := by
        filter_upwards [hpre] with e he
        exact hτ_spec e he
      refine ContinuousAt.congr ?_ hev2
      exact hAcont.continuousAt.comp (f := fun e : TotalSpace F E => ((s e.proj)⁻¹, e))
        (hsc.inv.prodMk continuousAt_id)
    exact continuous_quot_mk.continuousAt.comp hτc
  exact ⟨ρ, hρ', ⟨⟨Equiv.ofBijective Φ0 ⟨hinj, hsurj⟩, hΦ0, hc2⟩, fun g v => rfl⟩⟩
