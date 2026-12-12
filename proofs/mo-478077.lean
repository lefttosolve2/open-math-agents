import OMAStatements.S_mo_478077

open Filter Topology

private theorem nonsingular (F : ℂ × ℂ → ℂ × ℂ) (x : ℂ × ℂ)
    (ha : AnalyticAt ℂ F x) (hbase : ∀ᶠ w in 𝓝 x, (F w).1 = w.1)
    (b : ℂ → ℂ) (hb : AnalyticAt ℂ b (F x).2)
    (hl : ∀ᶠ z in 𝓝 x.2, b (F (x.1, z)).2 = z) :
    Function.Bijective (fderiv ℂ F x) := by
  let D := fderiv ℂ F x
  have hd : HasFDerivAt F D x := ha.hasStrictFDerivAt.hasFDerivAt
  have hfst : ∀ v, (D v).1 = v.1 := by
    have e := hd.fst.unique (hasFDerivAt_fst.congr_of_eventuallyEq hbase)
    exact fun v => DFunLike.congr_fun e v
  have hv : HasDerivAt (fun z => (F (x.1, z)).2) (D (0, 1)).2 x.2 :=
    HasFDerivAt.comp_hasDerivAt (l := fun w => (F w).2) (l' := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp D) x.2 hd.snd
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  have hn : (D (0, 1)).2 ≠ 0 := by
    have h := hb.differentiableAt.hasDerivAt.comp x.2 hv
    have e := h.unique ((hasDerivAt_id' x.2).congr_of_eventuallyEq hl)
    intro hz
    simp [hz] at e
  have hi : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u,v⟩ he
    have hu := hfst (u,v)
    rw [he] at hu
    change (0 : ℂ) = u at hu
    subst u
    have h : v • D (0,1) = 0 := by
      rw [← map_smul]
      simpa using he
    have hv0 : v * (D (0,1)).2 = 0 := congrArg Prod.snd h
    rw [(mul_eq_zero.mp hv0).resolve_right hn]
    rfl
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi⟩

private theorem inverseGerm (F : ℂ × ℂ → ℂ × ℂ) (x : ℂ × ℂ)
    (ha : AnalyticAt ℂ F x) (h : Function.Bijective (fderiv ℂ F x)) :
    ∃ r : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ r (F x) ∧
      (∀ᶠ w in 𝓝 x, r (F w) = w) ∧ (∀ᶠ y in 𝓝 (F x), F (r y) = y) := by
  let i := ContinuousLinearEquiv.ofBijective (fderiv ℂ F x)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
  have hd : HasStrictFDerivAt F (i : _ →L[ℂ] _) x := ha.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph F
  refine ⟨e.symm, ?_, hd.eventually_left_inverse, hd.eventually_right_inverse⟩
  obtain ⟨s, hs⟩ := ha
  have he : s 1 = (continuousMultilinearCurryFin1 ℂ (ℂ × ℂ) (ℂ × ℂ)).symm
      (i : _ →L[ℂ] _) := by
    apply (continuousMultilinearCurryFin1 ℂ (ℂ × ℂ) (ℂ × ℂ)).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hs.hasFDerivAt.unique hd.hasFDerivAt
  exact ⟨_, e.hasFPowerSeriesAt_symm (i := i) hd.mem_toOpenPartialHomeomorph_source hs he⟩

theorem OMA.solution : type_of% @OMA.S_mo_478077.main := by
  intro J _ p q c hq hover hsrc hadapt ha hf x
  have hs := hsrc x
  have hbase : ∀ᶠ w in 𝓝 x, ((c x ∘ q) w).1 = w.1 := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds ((c x).open_source.mem_nhds hs)]
      with w hw
    exact (hadapt x (q w) hw).trans (hover w)
  obtain ⟨b, hb, hl⟩ := hf x
  have hi := nonsingular (c x ∘ q) x (ha x) hbase b hb hl
  obtain ⟨r, hr, hleft, hright⟩ := inverseGerm (c x ∘ q) x (ha x) hi
  refine ⟨hi, r ∘ c x, ?_, hleft, ?_⟩
  · apply hr.congr
    filter_upwards [(c x).eventually_right_inverse ((c x).map_source hs)] with y hy
    exact congrArg r hy.symm
  · have hc := (c x).continuousAt hs
    have ht : Tendsto (r ∘ c x) (𝓝 (q x)) (𝓝 x) := by
      have ht' : Tendsto (r ∘ c x) (𝓝 (q x)) (𝓝 (r ((c x ∘ q) x))) :=
        hr.continuousAt.tendsto.comp hc.tendsto
      rwa [hleft.self_of_nhds] at ht'
    have hu := (hq.tendsto x).comp ht
    filter_upwards [hc.tendsto.eventually hright, (c x).open_source.mem_nhds hs,
      hu ((c x).open_source.mem_nhds hs)] with y hy hy' hy''
    exact (c x).injOn hy'' hy' hy
