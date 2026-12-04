import OMAStatements.S_arxiv_2111_11970

open Set Filter MeasureTheory OMA.S_arxiv_2111_11970

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let v₀ : V := (‖x‖⁻¹ : ℝ) • x
  have hv₀ : ‖v₀‖ = 1 := by
    dsimp [v₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hc0_pos : 0 < mass μ π v₀ v₀ (F 0) := by
    have hcont_f : Continuous (fun g : G => ‖inner ℂ (π g v₀) v₀‖ ^ 2) :=
      ((hcont v₀).inner continuous_const).norm.pow 2
    have hval1 : ‖inner ℂ (π 1 v₀) v₀‖ ^ 2 = 1 := by
      rw [map_one]
      change ‖inner ℂ v₀ v₀‖ ^ 2 = 1
      rw [inner_self_eq_norm_sq_to_K, hv₀]
      norm_num
    let U : Set G := F 0 ∩ {g : G | (1 / 2 : ℝ) < ‖inner ℂ (π g v₀) v₀‖ ^ 2}
    have hU_open : IsOpen U :=
      (hopen 0).inter (isOpen_lt continuous_const hcont_f)
    have h1U : (1 : G) ∈ U := ⟨hone, by
      change (1 / 2 : ℝ) < ‖inner ℂ (π 1 v₀) v₀‖ ^ 2
      rw [hval1]; norm_num⟩
    have hμU_pos : 0 < μ U := hU_open.measure_pos μ ⟨1, h1U⟩
    have hle : ENNReal.ofReal (1 / 2 : ℝ) * μ U ≤ mass μ π v₀ v₀ (F 0) := by
      unfold mass
      rw [withDensity_apply _ (hopen 0).measurableSet]
      calc ENNReal.ofReal (1 / 2 : ℝ) * μ U
          = ∫⁻ _ in U, ENNReal.ofReal (1 / 2 : ℝ) ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ g in U, density π v₀ v₀ g ∂μ := by
            refine setLIntegral_mono' hU_open.measurableSet fun g hg => ?_
            exact ENNReal.ofReal_le_ofReal (le_of_lt hg.2)
        _ ≤ ∫⁻ g in F 0, density π v₀ v₀ g ∂μ :=
            lintegral_mono_set Set.inter_subset_left
    have hpos_prod : 0 < ENNReal.ofReal (1 / 2 : ℝ) * μ U :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hμU_pos.ne'
    exact lt_of_lt_of_le hpos_prod hle
  have hc0_ne0 : mass μ π v₀ v₀ (F 0) ≠ 0 := hc0_pos.ne'
  have hc0_le : ∀ n : ℕ, mass μ π v₀ v₀ (F 0) ≤ mass μ π v₀ v₀ (F n) := fun n =>
    measure_mono (hmono (Nat.zero_le n))
  refine ⟨v₀, hv₀, ?_, ?_⟩
  · intro v w
    refine ⟨mass μ π v w univ / mass μ π v₀ v₀ (F 0),
      ENNReal.div_ne_top (hsq v w) hc0_ne0, fun n => ?_⟩
    exact ENNReal.div_le_div (measure_mono (Set.subset_univ _)) (hc0_le n)
  · intro v w K hK ε hε
    let ν : Measure G := mass μ π v w
    haveI hfin : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr (hsq v w)⟩
    have hδ_pos : 0 < ε * mass μ π v₀ v₀ (F 0) :=
      ENNReal.mul_pos hε.ne' hc0_ne0
    have hcompl_tend : Tendsto (fun m : ℕ => ν (F m)ᶜ) atTop (nhds 0) := by
      have hanti : Antitone (fun m : ℕ => (F m)ᶜ) := fun a b hab =>
        Set.compl_subset_compl.mpr (hmono hab)
      have hinter : (⋂ m : ℕ, (F m)ᶜ) = ∅ := by
        rw [← Set.compl_iUnion, hcover, Set.compl_univ]
      have hmeas : ∀ m, NullMeasurableSet (F m)ᶜ ν := fun m =>
        (hopen m).measurableSet.compl.nullMeasurableSet
      have hne_top : ∃ m, ν (F m)ᶜ ≠ ⊤ := ⟨0, measure_ne_top ν _⟩
      simpa [hinter, Function.comp_def] using tendsto_measure_iInter_atTop hmeas hanti hne_top
    have hev_m : ∀ᶠ m : ℕ in atTop, ν (F m)ᶜ < ε * mass μ π v₀ v₀ (F 0) :=
      hcompl_tend.eventually (Iio_mem_nhds hδ_pos)
    obtain ⟨m, hm⟩ := hev_m.exists
    let KFm : Set G := (fun p : G × G => p.1 * p.2) '' (K ×ˢ closure (F m))
    let Kinv : Set G := (·⁻¹) '' K
    let C : Set G := closure (F m) ∪ (fun p : G × G => p.1 * p.2) '' (KFm ×ˢ Kinv)
    have hC_comp : IsCompact C := by
      refine (hcompact m).union ?_
      have h1 : IsCompact KFm := (hK.prod (hcompact m)).image continuous_mul
      have h2 : IsCompact Kinv := hK.image continuous_inv
      exact (h1.prod h2).image continuous_mul
    have hC_sub : C ⊆ ⋃ n : ℕ, F n := by rw [hcover]; exact Set.subset_univ _
    obtain ⟨t, ht⟩ := hC_comp.elim_finite_subcover F hopen hC_sub
    let N : ℕ := t.sup id
    have hC_sub_N : C ⊆ F N := by
      refine ht.trans ?_
      intro g hg
      simp only [Set.mem_iUnion] at hg
      rcases hg with ⟨k, hk, hgk⟩
      exact hmono (Finset.le_sup (f := id) hk) hgk
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn a ha b hb => ?_⟩
    have hFm_sub_Fn : F m ⊆ F n :=
      subset_closure.trans ((Set.subset_union_left.trans hC_sub_N).trans (hmono hn))
    have hFm_sub_sh : F m ⊆ shifted (F n) a b := by
      intro g hg
      change b * g * a⁻¹ ∈ F n
      have hmem1 : b * g ∈ KFm := ⟨(b, g), ⟨hb, subset_closure hg⟩, rfl⟩
      have hmem2 : a⁻¹ ∈ Kinv := ⟨a, ha, rfl⟩
      have hmem3 : b * g * a⁻¹ ∈ (fun p : G × G => p.1 * p.2) '' (KFm ×ˢ Kinv) :=
        ⟨(b * g, a⁻¹), ⟨hmem1, hmem2⟩, rfl⟩
      exact hmono hn (hC_sub_N (Or.inr hmem3))
    have hsymm_sub : symmDiff (F n) (shifted (F n) a b) ⊆ (F m)ᶜ := by
      intro g hg hgFm
      rcases hg with ⟨_, hnot⟩ | ⟨_, hnot⟩
      · exact hnot (hFm_sub_sh hgFm)
      · exact hnot (hFm_sub_Fn hgFm)
    have hmeas_le : ν (symmDiff (F n) (shifted (F n) a b)) ≤ ε * mass μ π v₀ v₀ (F 0) :=
      (measure_mono hsymm_sub).trans (le_of_lt hm)
    haveI : IsFiniteMeasure (mass μ π v₀ v₀) := ⟨lt_top_iff_ne_top.mpr (hsq v₀ v₀)⟩
    calc ν (symmDiff (F n) (shifted (F n) a b)) / mass μ π v₀ v₀ (F n)
        ≤ (ε * mass μ π v₀ v₀ (F 0)) / mass μ π v₀ v₀ (F 0) :=
          ENNReal.div_le_div hmeas_le (hc0_le n)
      _ = ε := ENNReal.mul_div_cancel_right hc0_ne0 (measure_ne_top (mass μ π v₀ v₀) (F 0))
