import OMAStatements.S_mo_224130

open MeasureTheory ProbabilityTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_224130.main := by
  intro μ _ _
  set F : ℝ → ℝ := fun x => cdf μ x with hFdef
  have hFmono : Monotone F := monotone_cdf μ
  have hFmeas : Measurable F := hFmono.measurable
  -- continuity
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [hFmono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    have h1 := (cdf μ).measure_singleton x
    rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h1
    have h2 : Function.leftLim F x ≤ F x := hFmono.leftLim_le le_rfl
    simp only [hFdef] at h2 ⊢
    linarith
  set S : ℝ → Set ℝ := fun y => {x | y ≤ F x} with hS
  set g : ℝ → ℝ := fun y => if y ∈ Ioo (0:ℝ) 1 then sInf (S y) else 0 with hg
  have hne : ∀ y ∈ Ioo (0:ℝ) 1, (S y).Nonempty := by
    intro y hy
    have := (tendsto_cdf_atTop (μ := μ)).eventually (lt_mem_nhds hy.2)
    obtain ⟨x, hx⟩ := this.exists
    exact ⟨x, le_of_lt hx⟩
  have hbdd : ∀ y ∈ Ioo (0:ℝ) 1, BddBelow (S y) := by
    intro y hy
    have := (tendsto_cdf_atBot (μ := μ)).eventually (gt_mem_nhds hy.1)
    obtain ⟨x0, hx0⟩ := Filter.eventually_atBot.1 this
    refine ⟨x0, fun x hx => ?_⟩
    by_contra h
    push_neg at h
    have := hx0 x h.le
    simp only [hS, mem_setOf_eq] at hx
    linarith
  have hclosed : ∀ y, IsClosed (S y) := fun y => isClosed_le continuous_const hFcont
  have hmem : ∀ y ∈ Ioo (0:ℝ) 1, g y ∈ S y := by
    intro y hy
    simp only [hg, if_pos hy]
    exact (hclosed y).csInf_mem (hne y hy) (hbdd y hy)
  have hgal : ∀ y ∈ Ioo (0:ℝ) 1, ∀ x, g y ≤ x ↔ y ≤ F x := by
    intro y hy x
    constructor
    · intro h
      exact le_trans (hmem y hy) (hFmono h)
    · intro h
      simp only [hg, if_pos hy]
      exact csInf_le (hbdd y hy) h
  have hFg : ∀ y ∈ Ioo (0:ℝ) 1, F (g y) = y := by
    intro y hy
    refine le_antisymm ?_ (hmem y hy)
    by_contra h
    push_neg at h
    have ht : Tendsto F (𝓝[<] (g y)) (𝓝 (F (g y))) :=
      (hFcont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hev := (ht.eventually (lt_mem_nhds h)).and self_mem_nhdsWithin
    obtain ⟨x, hx1, hx2⟩ := hev.exists
    have := (hgal y hy x).2 hx1.le
    exact absurd hx2 (not_lt.2 this)
  have hgmeas : Measurable g := by
    refine measurable_of_Iic fun x => ?_
    have : g ⁻¹' Iic x = (Ioo (0:ℝ) 1 ∩ Iic (F x)) ∪ ((Ioo (0:ℝ) 1)ᶜ ∩ {_y | 0 ≤ x}) := by
      ext y
      by_cases hy : y ∈ Ioo (0:ℝ) 1
      · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hy, true_and, mem_compl_iff,
          not_true_eq_false, false_and, or_false]
        exact hgal y hy x
      · have h0 : g y = 0 := by simp only [hg, if_neg hy]
        rw [mem_preimage, mem_Iic, h0]
        simp [hy]
    rw [this]
    exact (measurableSet_Ioo.inter measurableSet_Iic).union
      (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
  have hL : volume.restrict (Icc (0:ℝ) 1) = volume.restrict (Ioo (0:ℝ) 1) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  rw [hL]
  set L := volume.restrict (Ioo (0:ℝ) 1) with hLdef
  have hgmap : L.map g = μ := by
    have : IsFiniteMeasure L := by
      rw [hLdef]; infer_instance
    refine Measure.ext_of_Iic _ _ fun x => ?_
    rw [Measure.map_apply hgmeas measurableSet_Iic, hLdef,
      Measure.restrict_apply (hgmeas measurableSet_Iic), ← ofReal_cdf]
    have : g ⁻¹' Iic x ∩ Ioo 0 1 = Iic (F x) ∩ Ioo 0 1 := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hgal y h2 x).1 h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(hgal y h2 x).2 h1, h2⟩
    rw [this]
    rcases (cdf_le_one μ x).lt_or_eq with h | h
    · have : Iic (F x) ∩ Ioo 0 1 = Ioc 0 (F x) := by
        ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [this, Real.volume_Ioc, sub_zero]
    · have : Iic (F x) ∩ Ioo 0 1 = Ioo 0 1 := by
        rw [show F x = 1 from h]
        exact inter_eq_right.2 (Ioo_subset_Iio_self.trans Iio_subset_Iic_self)
      rw [this, Real.volume_Ioo, sub_zero, show cdf μ x = 1 from h]
  have hae : ∀ᵐ y ∂L, F (g y) = y := by
    rw [hLdef, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall hFg
  have hFmap : μ.map F = L := by
    rw [← hgmap, Measure.map_map hFmeas hgmeas]
    rw [Measure.map_congr (show (F ∘ g) =ᵐ[L] id from hae), Measure.map_id]
  refine ⟨F, g, hFmeas, hgmeas, hFmap, hgmap, ?_, hae⟩
  rw [← hgmap]
  refine (ae_map_iff hgmeas.aemeasurable
    (measurableSet_eq_fun (hgmeas.comp hFmeas) measurable_id)).2 ?_
  filter_upwards [hae] with y hy
  show g (F (g y)) = g y
  rw [hy]
