import OMAStatements.S_mo_210316

open MeasureTheory Set Filter Metric Topology

lemma key210316 (A : Set ℝ) (hAm : MeasurableSet A) (hA : volume A ≠ 0) :
    volume {t : ℝ | ∀ q : ℚ, t + (q : ℝ) ∉ A} = 0 := by
  by_contra hne
  set Bc : Set ℝ := {t : ℝ | ∀ q : ℚ, t + (q : ℝ) ∉ A} with hBc
  obtain ⟨x0, hx0A, hx0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hA
    (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) A)
  obtain ⟨y, hyB, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) Bc)
  have h34 : (3/4 : ENNReal) < 1 := by
    rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num
  have e1 := hx0.eventually (lt_mem_nhds h34)
  have e2 := hy.eventually (lt_mem_nhds h34)
  obtain ⟨ε1, hε1, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 e1
  obtain ⟨ε2, hε2, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 e2
  have hε1' : (0:ℝ) < ε1 := hε1
  have hε2' : (0:ℝ) < ε2 := hε2
  set s : ℝ := min ε1 (ε2 / 2) / 2 with hs
  have hs0 : 0 < s := by
    have : 0 < min ε1 (ε2 / 2) := lt_min hε1' (by linarith)
    simp only [hs]; linarith
  have hs1 : s < ε1 := by
    have := min_le_left ε1 (ε2 / 2)
    have : 0 < min ε1 (ε2 / 2) := lt_min hε1' (by linarith)
    simp only [hs]; linarith
  have hs2 : 2 * s < ε2 := by
    have := min_le_right ε1 (ε2 / 2)
    have : 0 < min ε1 (ε2 / 2) := lt_min hε1' (by linarith)
    simp only [hs]; linarith
  have ha := h1 (show s ∈ Ioo 0 ε1 from ⟨hs0, hs1⟩)
  have hb := h2 (show 2 * s ∈ Ioo 0 ε2 from ⟨by linarith, hs2⟩)
  simp only [mem_setOf_eq, Real.volume_closedBall] at ha hb
  rw [ENNReal.lt_div_iff_mul_lt (Or.inr (ENNReal.div_ne_top (by simp) (by simp))) (Or.inl ENNReal.ofReal_ne_top)] at ha
  rw [ENNReal.lt_div_iff_mul_lt (Or.inr (ENNReal.div_ne_top (by simp) (by simp))) (Or.inl ENNReal.ofReal_ne_top)] at hb
  -- rational q
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x0 - y - s < x0 - y + s by linarith)
  have hyq : y + q ∈ Bc := by
    intro p hp
    apply hyB (q + p)
    simpa [add_assoc] using hp
  have hBm : MeasurableSet Bc := by
    have : Bc = ⋂ q : ℚ, (fun t : ℝ => t + (q : ℝ)) ⁻¹' Aᶜ := by
      ext t; simp [hBc]
    rw [this]
    exact MeasurableSet.iInter fun q => hAm.compl.preimage (measurable_add_const _)
  have hbb : volume (Bc ∩ closedBall y (2 * s)) ≤ volume (Bc ∩ closedBall (y + q) (2 * s)) := by
    calc volume (Bc ∩ closedBall y (2 * s))
        ≤ volume ((fun t : ℝ => t + (q : ℝ)) ⁻¹' (Bc ∩ closedBall (y + q) (2 * s))) := by
          apply measure_mono
          intro t ht
          refine ⟨?_, ?_⟩
          · intro p hp
            apply ht.1 (q + p)
            simpa [add_assoc, add_comm, add_left_comm] using hp
          · simpa [dist_eq_norm] using ht.2
      _ = _ := measure_preimage_add_right _ _ _
  have hdisj : Disjoint (A ∩ closedBall x0 s) (Bc ∩ closedBall (y + q) (2 * s)) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    exact ht'.1 0 (by simpa using ht.1)
  have hsub : volume (A ∩ closedBall x0 s) + volume (Bc ∩ closedBall (y + q) (2 * s))
      ≤ ENNReal.ofReal (2 * (2 * s)) := by
    rw [← measure_union hdisj (hBm.inter measurableSet_closedBall)]
    rw [← Real.volume_closedBall (y + q) (2 * s)]
    apply measure_mono
    intro t ht
    rcases ht with ht | ht
    · have h := ht.2
      rw [mem_closedBall, Real.dist_eq, abs_le] at h
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [h.1, h.2]
    · exact ht.2
  have hlt : ENNReal.ofReal (2 * (2 * s)) < volume (A ∩ closedBall x0 s) + volume (Bc ∩ closedBall (y + q) (2 * s)) := by
    have e3 : (3/4 : ENNReal) * ENNReal.ofReal (2 * s) = ENNReal.ofReal (3/2 * s) := by
      rw [show (3/4 : ENNReal) = ENNReal.ofReal (3/4) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have e4 : (3/4 : ENNReal) * ENNReal.ofReal (2 * (2 * s)) = ENNReal.ofReal (3 * s) := by
      rw [show (3/4 : ENNReal) = ENNReal.ofReal (3/4) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [e3] at ha
    rw [e4] at hb
    have : ENNReal.ofReal (3/2 * s) + ENNReal.ofReal (3 * s) = ENNReal.ofReal (9/2 * s) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    calc ENNReal.ofReal (2 * (2 * s)) < ENNReal.ofReal (9/2 * s) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith
      _ = _ := this.symm
      _ < _ := ENNReal.add_lt_add ha (lt_of_lt_of_le hb hbb)
  exact absurd hsub (not_le.2 hlt)

theorem OMA.solution : type_of% @OMA.S_mo_210316.main := by
  intro A hAm hAsub hApos
  refine ⟨(Rat.castHom ℝ : ℚ →+* ℝ).toAddMonoidHom.range, ?_, ?_⟩
  · have : ((Rat.castHom ℝ : ℚ →+* ℝ).toAddMonoidHom.range : Set ℝ) = Set.range (fun q : ℚ => (q : ℝ)) := by
      ext x; simp
    rw [this]
    exact Set.countable_range _
  · have h0 := key210316 A hAm hApos.ne'
    set S : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ g ∈ (Rat.castHom ℝ : ℚ →+* ℝ).toAddMonoidHom.range, t + g ∈ A}
      with hS
    have hsub : S ⊆ Set.Icc (0:ℝ) 1 := fun t ht => ht.1
    have hsup : Set.Icc (0:ℝ) 1 \ {t : ℝ | ∀ q : ℚ, t + (q : ℝ) ∉ A} ⊆ S := by
      intro t ht
      refine ⟨ht.1, ?_⟩
      by_contra hcon
      apply ht.2
      intro q hq
      exact hcon ⟨(q : ℝ), ⟨q, rfl⟩, hq⟩
    apply le_antisymm
    · calc volume S ≤ volume (Set.Icc (0:ℝ) 1) := measure_mono hsub
        _ = 1 := by simp
    · calc (1 : ENNReal) = volume (Set.Icc (0:ℝ) 1) := by simp
        _ = volume (Set.Icc (0:ℝ) 1 \ {t : ℝ | ∀ q : ℚ, t + (q : ℝ) ∉ A}) :=
          (measure_sdiff_null h0).symm
        _ ≤ volume S := measure_mono hsup
