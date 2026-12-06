import OMAStatements.S_mo_91829
import Mathlib

-- Monotone rearrangement: g is the generalized inverse of the distribution function of f.
open MeasureTheory Set

lemma rc91 {μ : Measure ℝ} [IsFiniteMeasure μ] {y : ℝ} {c : ENNReal}
    (h : ∀ y', y < y' → c ≤ μ (Iic y')) : c ≤ μ (Iic y) := by
  have hI : (⋂ n : ℕ, Iic (y + 1 / ((n : ℝ) + 1))) = Iic y := by
    ext x
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro hx
      by_contra hxy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hxy))
      have := hx n
      linarith
    · intro hx n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [← hI, Antitone.measure_iInter]
  · exact le_iInf fun n => h _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  · intro n k hnk
    apply Iic_subset_Iic.2
    have h1 : ((n : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      have := (Nat.cast_le (α := ℝ)).2 hnk
      linarith
    have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith
  · intro n
    exact measurableSet_Iic.nullMeasurableSet
  · exact ⟨0, measure_ne_top _ _⟩

theorem OMA.solution : type_of% @OMA.S_mo_91829.main := by
  intro a b hab f hf hpos
  set I : Set ℝ := Icc a b with hIdef
  set ν : Measure ℝ := volume.restrict I with hνdef
  have hfm : AEMeasurable f ν := hf.aemeasurable measurableSet_Icc
  set μf : Measure ℝ := ν.map f with hμfdef
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, I, Real.volume_Icc]⟩
  haveI : IsFiniteMeasure μf := by rw [hμfdef]; infer_instance
  have hcpt : IsCompact I := isCompact_Icc
  have hne : I.Nonempty := nonempty_Icc.2 hab.le
  obtain ⟨xM, hxMI, hxM⟩ := hcpt.exists_isMaxOn hne hf
  obtain ⟨xm, hxmI, hxm⟩ := hcpt.exists_isMinOn hne hf
  have hxM' := isMaxOn_iff.1 hxM
  have hxm' := isMinOn_iff.1 hxm
  have hm : sInf (f '' I) = f xm :=
    IsLeast.csInf_eq ⟨mem_image_of_mem f hxmI, forall_mem_image.2 hxm'⟩
  have hM : sSup (f '' I) = f xM :=
    IsGreatest.csSup_eq ⟨mem_image_of_mem f hxMI, forall_mem_image.2 hxM'⟩
  rw [hm, hM]
  set m := f xm
  set M := f xM
  have hmeasF : ∀ y, μf (Iic y) = volume (f ⁻¹' Iic y ∩ I) := fun y => by
    rw [hμfdef, Measure.map_apply_of_aemeasurable hfm measurableSet_Iic,
      Measure.restrict_apply' measurableSet_Icc]
  have F1 : ∀ y, y < m → μf (Iic y) = 0 := by
    intro y hy
    rw [hmeasF]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
    intro hx hxI
    have := hxm' x hxI
    linarith
  have F2 : ∀ y, M ≤ y → μf (Iic y) = ENNReal.ofReal (b - a) := by
    intro y hy
    rw [hmeasF, inter_eq_right.2, Real.volume_Icc]
    intro x hxI
    simp only [mem_preimage, mem_Iic]
    exact (hxM' x hxI).trans hy
  have F3 : ∀ y, μf (Iic y) ≤ ENNReal.ofReal (b - a) := by
    intro y
    rw [hmeasF, ← Real.volume_Icc]
    exact measure_mono inter_subset_right
  have F5 : ∀ y, y < M → μf (Iic y) < ENNReal.ofReal (b - a) := by
    intro y hy
    have hev : ∀ᶠ x in nhdsWithin xM I, y < f x := (hf xM hxMI).eventually (lt_mem_nhds hy)
    obtain ⟨u, hu, hxu, hsub⟩ := mem_nhdsWithin.1 hev
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu xM hxu
    set p := max a (xM - ε)
    set q := min b (xM + ε)
    have hpq : p < q := by
      have hxa : a ≤ xM := hxMI.1
      have hxb : xM ≤ b := hxMI.2
      apply max_lt <;> apply lt_min <;> linarith
    have hJI : Ioo p q ⊆ I := fun x hx =>
      ⟨le_trans (le_max_left _ _) hx.1.le, le_trans hx.2.le (min_le_left _ _)⟩
    have hJ : Ioo p q ⊆ {x | y < f x} := by
      intro x hx
      apply hsub
      refine ⟨hball ?_, hJI hx⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [hx.1, le_max_right a (xM - ε)]
      · linarith [hx.2, min_le_right b (xM + ε)]
    rw [hmeasF]
    calc volume (f ⁻¹' Iic y ∩ I) ≤ volume (I \ Ioo p q) := by
          apply measure_mono
          intro x hx
          refine ⟨hx.2, fun hxJ => ?_⟩
          have h1 := hJ hxJ
          have h2 : f x ≤ y := hx.1
          simp only [mem_setOf_eq] at h1
          linarith
      _ = volume I - volume (Ioo p q) :=
          measure_diff hJI measurableSet_Ioo.nullMeasurableSet measure_Ioo_lt_top.ne
      _ < ENNReal.ofReal (b - a) := by
          rw [Real.volume_Icc, Real.volume_Ioo]
          apply ENNReal.sub_lt_self ENNReal.ofReal_ne_top
          · simp [hab]
          · simp [hpq]
  set S : ℝ → Set ℝ := fun z => {y | ENNReal.ofReal (z - a) ≤ μf (Iic y)} with hSdef
  have Sne : ∀ z ∈ Ioc a b, M ∈ S z := by
    intro z hz
    simp only [S, mem_setOf_eq]
    rw [F2 M le_rfl]
    exact ENNReal.ofReal_le_ofReal (by linarith [hz.2])
  have Slb : ∀ z ∈ Ioc a b, ∀ y ∈ S z, m ≤ y := by
    intro z hz y hy
    by_contra hlt
    simp only [S, mem_setOf_eq] at hy
    rw [F1 y (not_le.1 hlt)] at hy
    have : z - a ≤ 0 := by simpa using hy
    linarith [hz.1]
  have Sbdd : ∀ z ∈ Ioc a b, BddBelow (S z) := fun z hz => ⟨m, Slb z hz⟩
  have key : ∀ z ∈ Ioc a b, ∀ y, (sInf (S z) ≤ y ↔ ENNReal.ofReal (z - a) ≤ μf (Iic y)) := by
    intro z hz y
    constructor
    · intro hle
      apply rc91
      intro y' hy'
      obtain ⟨w, hw, hwy⟩ := exists_lt_of_csInf_lt ⟨M, Sne z hz⟩ (lt_of_le_of_lt hle hy')
      exact le_trans hw (measure_mono (Iic_subset_Iic.2 hwy.le))
    · intro hy
      exact csInf_le (Sbdd z hz) hy
  set g : ℝ → ℝ := fun x => if x ≤ a then m else sInf (S (min x b)) with hgdef
  have hmin : ∀ x, a < x → min x b ∈ Ioc a b := fun x hx =>
    ⟨lt_min hx hab, min_le_right _ _⟩
  have glb : ∀ x, m ≤ g x := by
    intro x
    simp only [g]
    split_ifs with hx
    · exact le_rfl
    · exact le_csInf ⟨M, Sne _ (hmin x (not_le.1 hx))⟩ (Slb _ (hmin x (not_le.1 hx)))
  have gmono : Monotone g := by
    intro x x' hxx'
    by_cases hx' : x' ≤ a
    · have hx : x ≤ a := hxx'.trans hx'
      simp only [g, if_pos hx, if_pos hx', le_refl]
    · by_cases hx : x ≤ a
      · simp only [g, if_pos hx]
        exact glb x' |>.trans_eq' (by simp [g, if_pos hx]) |>.trans (by simp [g, if_neg hx'])
      · simp only [g, if_neg hx, if_neg hx']
        apply csInf_le_csInf (Sbdd _ (hmin x (not_le.1 hx))) ⟨M, Sne _ (hmin x' (not_le.1 hx'))⟩
        intro y hy
        simp only [S, mem_setOf_eq] at hy ⊢
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) hy
        have : min x b ≤ min x' b := min_le_min_right b hxx'
        linarith
  have hg : Measurable g := gmono.measurable
  have hga : g a = m := by simp [g]
  have hgb : g b = M := by
    have hb' : ¬ b ≤ a := not_le.2 hab
    simp only [g, if_neg hb', min_self]
    have hbI : b ∈ Ioc a b := ⟨hab, le_rfl⟩
    apply le_antisymm (csInf_le (Sbdd b hbI) (Sne b hbI))
    by_contra hlt
    have h1 := (key b hbI (sInf (S b))).1 le_rfl
    have h2 := F5 _ (not_le.1 hlt)
    exact absurd h1 (not_le.2 h2)
  have hdist : ν.map g = μf := by
    haveI : IsFiniteMeasure (ν.map g) := inferInstance
    apply Measure.ext_of_Iic
    intro y
    rw [Measure.map_apply hg measurableSet_Iic, Measure.restrict_apply' measurableSet_Icc]
    by_cases hy : y < m
    · rw [F1 y hy]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro hgx
      have := glb x
      linarith
    · have hfin : μf (Iic y) ≠ ⊤ := measure_ne_top _ _
      set F := (μf (Iic y)).toReal with hF
      have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
      have hFb : F ≤ b - a := ENNReal.toReal_le_of_le_ofReal (by linarith) (F3 y)
      have hset : g ⁻¹' Iic y ∩ I = Icc a (a + F) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, I]
        constructor
        · rintro ⟨hgx, hxa, hxb⟩
          refine ⟨hxa, ?_⟩
          rcases eq_or_lt_of_le hxa with hxa' | hxa'
          · rw [← hxa']; linarith
          · have hx' : ¬ x ≤ a := not_le.2 hxa'
            have hmx : min x b = x := min_eq_left hxb
            have hz : x ∈ Ioc a b := ⟨hxa', hxb⟩
            simp only [g, if_neg hx', hmx] at hgx
            have := (key x hz y).1 hgx
            have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 this
            linarith
        · rintro ⟨hxa, hxF⟩
          have hxb : x ≤ b := by linarith
          refine ⟨?_, hxa, hxb⟩
          rcases eq_or_lt_of_le hxa with hxa' | hxa'
          · rw [← hxa', hga]; exact not_lt.1 hy
          · have hx' : ¬ x ≤ a := not_le.2 hxa'
            have hmx : min x b = x := min_eq_left hxb
            have hz : x ∈ Ioc a b := ⟨hxa', hxb⟩
            simp only [g, if_neg hx', hmx]
            apply (key x hz y).2
            rw [ENNReal.ofReal_le_iff_le_toReal hfin]
            linarith
      rw [hset, Real.volume_Icc, show a + F - a = F by ring, hF, ENNReal.ofReal_toReal hfin]
  refine ⟨g, gmono.monotoneOn _, hga, hgb, fun s t => ?_⟩
  have eq1 : ∀ φ : ℝ → ℝ, (∫ x in Icc a b, {x | s ≤ φ x ∧ φ x ≤ t}.indicator φ x) =
      ∫ x, (Icc s t).indicator id (φ x) ∂ν := by
    intro φ
    congr 1
  have hφ : Measurable ((Icc s t).indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Icc
  rw [eq1 g, eq1 f, ← integral_map hg.aemeasurable hφ.aestronglyMeasurable,
    ← integral_map hfm hφ.aestronglyMeasurable, hdist]
