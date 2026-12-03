import OMAStatements.S_mo_91829

namespace OMA.X_mo_91829

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem X_main :
    ∀ (a b : ℝ), a < b → ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, 0 < f x) →
      ∃ g : ℝ → ℝ, MonotoneOn g (Set.Icc a b) ∧
        g a = sInf (f '' Set.Icc a b) ∧ g b = sSup (f '' Set.Icc a b) ∧
        ∀ s t : ℝ,
          ∫ x in Set.Icc a b, {x | s ≤ g x ∧ g x ≤ t}.indicator g x =
            ∫ x in Set.Icc a b, {x | s ≤ f x ∧ f x ≤ t}.indicator f x := by
  intro a b hab f hf _
  set K := Icc a b with hKdef
  set μ : Measure ℝ := volume.restrict K
  have hcK : IsCompact (f '' K) := isCompact_Icc.image_of_continuousOn hf
  have hne : (f '' K).Nonempty := ⟨f a, a, left_mem_Icc.2 hab.le, rfl⟩
  set m := sInf (f '' K)
  set M := sSup (f '' K)
  have hm : ∀ x ∈ K, m ≤ f x := fun x hx => csInf_le hcK.bddBelow ⟨x, hx, rfl⟩
  have hM : ∀ x ∈ K, f x ≤ M := fun x hx => le_csSup hcK.bddAbove ⟨x, hx, rfl⟩
  have hfae : AEMeasurable f μ := hf.aemeasurable measurableSet_Icc
  set G : ℝ → ℝ≥0∞ := fun y => μ (f ⁻¹' Iic y)
  have hGeq : ∀ y, G y = volume (f ⁻¹' Iic y ∩ K) := fun y => Measure.restrict_apply' measurableSet_Icc
  have hG0 : ∀ y, y < m → G y = 0 := by
    intro y hy
    rw [hGeq]
    convert measure_empty (μ := volume)
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith [hm x h2]
  have hGmono : Monotone G := fun y y' h => measure_mono (preimage_mono (Iic_subset_Iic.2 h))
  have hGtop : ∀ y, G y ≤ ENNReal.ofReal (b - a) := by
    intro y
    rw [hGeq, ← Real.volume_Icc]
    exact measure_mono inter_subset_right
  have hGne : ∀ y, G y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hGtop y)
  have hGM : G M = ENNReal.ofReal (b - a) := by
    rw [hGeq, ← Real.volume_Icc]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun h => h.2, fun h => ⟨hM x h, h⟩⟩
  have hGright : ∀ y, Tendsto G (𝓝[>] y) (𝓝 (G y)) := by
    intro y
    have h := tendsto_measure_biInter_gt (μ := μ) (s := fun r => f ⁻¹' Iic r) (a := y)
      (fun r _ => hfae.nullMeasurable measurableSet_Iic)
      (fun i j _ hij => preimage_mono (Iic_subset_Iic.2 hij))
      ⟨y + 1, by linarith, measure_ne_top _ _⟩
    have e : (⋂ r > y, f ⁻¹' Iic r) = f ⁻¹' Iic y := by
      ext x
      simp only [mem_iInter, mem_preimage, mem_Iic]
      exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense fun r hr => h r hr,
        fun h r hr => h.trans hr.le⟩
    rw [e] at h
    exact h
  set Q : ℝ → ℝ := fun u => sInf {y | ENNReal.ofReal u ≤ G y}
  have hQbdd : ∀ u, 0 < u → BddBelow {y | ENNReal.ofReal u ≤ G y} := by
    intro u hu
    refine ⟨m, fun y hy => ?_⟩
    by_contra h
    push Not at h
    have := hG0 y h
    simp only [mem_setOf_eq, this, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hy
    linarith
  have hQgal : ∀ u, 0 < u → u ≤ b - a → ∀ y, Q u ≤ y ↔ ENNReal.ofReal u ≤ G y := by
    intro u hu hub y
    have hnonempty : {y | ENNReal.ofReal u ≤ G y}.Nonempty :=
      ⟨M, by simp only [mem_setOf_eq, hGM]; exact ENNReal.ofReal_le_ofReal hub⟩
    constructor
    · intro hy
      have hev : ∀ᶠ y' in 𝓝[>] (Q u), ENNReal.ofReal u ≤ G y' := by
        filter_upwards [self_mem_nhdsWithin] with y' hy'
        obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hnonempty hy'
        exact le_trans hz (hGmono hzy.le)
      have hlim := ge_of_tendsto (hGright (Q u)) hev
      exact le_trans hlim (hGmono hy)
    · intro hy
      exact csInf_le (hQbdd u hu) hy
  have hQm : ∀ u, 0 < u → u ≤ b - a → m ≤ Q u := by
    intro u hu hub
    have hnonempty : {y | ENNReal.ofReal u ≤ G y}.Nonempty :=
      ⟨M, by simp only [mem_setOf_eq, hGM]; exact ENNReal.ofReal_le_ofReal hub⟩
    refine le_csInf hnonempty fun y hy => ?_
    by_contra h
    push Not at h
    have := hG0 y h
    simp only [mem_setOf_eq, this, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hy
    linarith
  have hQM : ∀ u, 0 < u → u ≤ b - a → Q u ≤ M := by
    intro u hu hub
    rw [hQgal u hu hub, hGM]
    exact ENNReal.ofReal_le_ofReal hub
  have hQmono : ∀ u u', 0 < u → u ≤ u' → u' ≤ b - a → Q u ≤ Q u' := by
    intro u u' hu huu hub
    rw [hQgal u hu (huu.trans hub)]
    have := (hQgal u' (hu.trans_le huu) hub (Q u')).1 le_rfl
    exact le_trans (ENNReal.ofReal_le_ofReal huu) this
  set g : ℝ → ℝ := fun x => if x ≤ a then m else if b ≤ x then M else Q (x - a)
  have hmM : m ≤ M := (hm a (left_mem_Icc.2 hab.le)).trans (hM a (left_mem_Icc.2 hab.le))
  have hgmono : Monotone g := by
    intro x x' hxx
    simp only [g]
    by_cases h1 : x ≤ a
    · rw [if_pos h1]
      by_cases h2 : x' ≤ a
      · rw [if_pos h2]
      · rw [if_neg h2]
        by_cases h3 : b ≤ x'
        · rw [if_pos h3]; exact hmM
        · rw [if_neg h3]; push Not at h2 h3; exact hQm _ (by linarith) (by linarith)
    · have h2 : ¬ x' ≤ a := fun h => h1 (hxx.trans h)
      rw [if_neg h1, if_neg h2]
      by_cases h3 : b ≤ x'
      · rw [if_pos h3]
        by_cases h4 : b ≤ x
        · rw [if_pos h4]
        · rw [if_neg h4]; push Not at h1 h4; exact hQM _ (by linarith) (by linarith)
      · have h4 : ¬ b ≤ x := fun h => h3 (h.trans hxx)
        rw [if_neg h3, if_neg h4]
        push Not at h1 h3
        exact hQmono _ _ (by linarith) (by linarith) (by linarith)
  have hgmeas : Measurable g := hgmono.measurable
  have hga : g a = m := by simp [g]
  have hgb : g b = M := by simp [g, not_le.2 hab]
  -- equimeasurability
  have hmap : μ.map g = μ.map f := by
    apply Measure.ext_of_Iic
    intro y
    rw [Measure.map_apply hgmeas measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hfae measurableSet_Iic]
    show μ (g ⁻¹' Iic y) = G y
    rw [Measure.restrict_apply' measurableSet_Icc]
    have hae : (g ⁻¹' Iic y ∩ Icc a b : Set ℝ) =ᵐ[volume] (g ⁻¹' Iic y ∩ Ioo a b : Set ℝ) :=
      (ae_eq_refl _).inter Ioo_ae_eq_Icc.symm
    rw [measure_congr hae]
    set c := (G y).toReal
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hcb : c ≤ b - a := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGtop y)
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hset : (g ⁻¹' Iic y ∩ Ioo a b : Set ℝ) = Ioo a b ∩ Iic (a + c) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
      constructor
      · rintro ⟨hgx, hxa, hxb⟩
        refine ⟨⟨hxa, hxb⟩, ?_⟩
        have hgx' : Q (x - a) ≤ y := by
          simpa [g, not_le.2 hxa, not_le.2 hxb] using hgx
        rw [hQgal (x - a) (by linarith) (by linarith)] at hgx'
        have := (ENNReal.ofReal_le_iff_le_toReal (hGne y)).1 hgx'
        linarith
      · rintro ⟨⟨hxa, hxb⟩, hxc⟩
        refine ⟨?_, hxa, hxb⟩
        have : Q (x - a) ≤ y := by
          rw [hQgal (x - a) (by linarith) (by linarith)]
          exact (ENNReal.ofReal_le_iff_le_toReal (hGne y)).2 (by linarith)
        simpa [g, not_le.2 hxa, not_le.2 hxb] using this
    rw [hset]
    have h1 : volume (Ioo a b ∩ Iic (a + c)) ≤ ENNReal.ofReal c := by
      calc volume (Ioo a b ∩ Iic (a + c)) ≤ volume (Ioc a (a + c)) :=
            measure_mono fun x hx => ⟨hx.1.1, hx.2⟩
        _ = ENNReal.ofReal c := by rw [Real.volume_Ioc]; ring_nf
    have h2 : ENNReal.ofReal c ≤ volume (Ioo a b ∩ Iic (a + c)) := by
      calc ENNReal.ofReal c = volume (Ioo a (a + c)) := by rw [Real.volume_Ioo]; ring_nf
        _ ≤ volume (Ioo a b ∩ Iic (a + c)) :=
            measure_mono fun x hx => ⟨⟨hx.1, by linarith [hx.2]⟩, hx.2.le⟩
    rw [le_antisymm h1 h2, ENNReal.ofReal_toReal (hGne y)]
  refine ⟨g, hgmono.monotoneOn _, hga, hgb, fun s t => ?_⟩
  set φ : ℝ → ℝ := (Icc s t).indicator id
  have hφ : Measurable φ := measurable_id.indicator measurableSet_Icc
  have e1 : ∀ h : ℝ → ℝ, (fun x => {x | s ≤ h x ∧ h x ≤ t}.indicator h x) = fun x => φ (h x) := by
    intro h
    funext x
    simp only [φ, Set.indicator_apply, mem_setOf_eq, mem_Icc, id]
  rw [e1 g, e1 f]
  show ∫ x, φ (g x) ∂μ = ∫ x, φ (f x) ∂μ
  rw [← integral_map hgmeas.aemeasurable hφ.aestronglyMeasurable,
    ← integral_map hfae hφ.aestronglyMeasurable, hmap]

end OMA.X_mo_91829

theorem OMA.solution : type_of% @OMA.S_mo_91829.main := OMA.X_mo_91829.X_main
