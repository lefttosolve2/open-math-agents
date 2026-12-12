import OMAStatements.S_mo_115772
open Filter MeasureTheory Set OMA.S_mo_115772
open scoped ENNReal

private lemma below (ν : Measure ℝ) (t : ℝ) : past ν t ≤ ν (Iic t) := by
  apply iSup_le
  intro q
  split
  · exact bot_le
  · exact measure_mono (Iic_subset_Iic.mpr q.property.le)

private lemma recover (ν : Measure ℝ) [NullSingletonClass ν] (t : ℝ)
    (ht : ν (Iic t) ≠ ∞) : past ν t = ν (Iic t) := by
  refine le_antisymm (below ν t) ?_
  let S := fun q : {q : ℚ // (q : ℝ) < t} => Iic (q.val : ℝ)
  have he : Iio t = ⋃ q, S q := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < t from hx)
      exact ⟨⟨q,hq'⟩, hq.le⟩
    · rintro ⟨q,hq⟩
      exact lt_of_le_of_lt hq q.property
  have hm : Monotone S := fun _ _ h => Iic_subset_Iic.mpr (Rat.cast_le.mpr h)
  rw [← measure_congr (μ := ν) (Iio_ae_eq_Iic (a := t)), he, hm.measure_iUnion]
  refine iSup_le fun q => le_iSup_of_le q ?_
  rw [if_neg (ne_top_of_le_ne_top ht (measure_mono (Iic_subset_Iic.mpr q.property.le)))]

private lemma event_eq (ν : Measure ℝ) [NullSingletonClass ν] (T t : ℝ) (hT : 0 ≤ T)
    (h0 : 0 ≤ t) (ht : t < T) (r : ℝ≥0∞) :
    stop T r ν ≤ t ↔ r ≤ past ν t := by
  let S := insert T {s | 0 ≤ s ∧ r ≤ past ν s}
  have b : BddBelow S := ⟨0, by rintro x (rfl | hx); exact hT; exact hx.1⟩
  refine ⟨?_, fun h => csInf_le b (show t ∈ S from Or.inr ⟨h0,h⟩)⟩
  intro h
  have near (u : ℝ) (hu : t < u) : ∃ s < u, r ≤ past ν s := by
    by_contra! hn
    obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hu ht)
    have lb : v ≤ sInf S := by
      refine le_csInf ⟨T, Or.inl rfl⟩ ?_
      rintro s (rfl | hs)
      · exact (lt_min_iff.mp hv').2.le
      exact le_of_not_gt fun hlt =>
        (hn s (hlt.trans (lt_min_iff.mp hv').1)).not_ge hs.2
    exact hv.not_ge (lb.trans h)
  by_cases fin : ∃ u > t, ν (Iic u) ≠ ∞
  · obtain ⟨u,hu,hfin⟩ := fin
    rw [recover ν t (ne_top_of_le_ne_top hfin (measure_mono (Iic_subset_Iic.mpr hu.le)))]
    let D := fun q : {q : ℚ // t < (q : ℝ)} => Iic (q.val : ℝ)
    have he : Iic t = ⋂ q, D q := by
      ext x
      rw [mem_iInter]
      constructor
      · exact fun hx q => le_trans hx q.property.le
      · intro hx
        by_contra! hn
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_of_not_ge (show ¬ x ≤ t from hn))
        exact hq'.not_ge (hx ⟨q,hq⟩)
    have mono : Monotone D := fun _ _ h => Iic_subset_Iic.mpr (Rat.cast_le.mpr h)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu
    have nf : ν (D ⟨q,hq⟩) ≠ ∞ :=
      ne_top_of_le_ne_top hfin (measure_mono (Iic_subset_Iic.mpr hq'.le))
    rw [he, mono.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet) ⟨_,nf⟩]
    refine le_iInf fun i => ?_
    obtain ⟨s,hs,hr⟩ := near _ i.property
    exact hr.trans ((below ν s).trans (measure_mono (Iic_subset_Iic.mpr hs.le)))
  · obtain ⟨s,_,hr⟩ := near T ht
    refine hr.trans (iSup_le fun q => ?_)
    split
    · exact bot_le
    · rename_i hq
      have le : (q.val : ℝ) ≤ t := le_of_not_gt (fun h => fin ⟨_,h,hq⟩)
      rcases le.eq_or_lt with he | hl
      · rw [he, recover ν t (he ▸ hq)]
      · exact le_iSup_of_le ⟨q.val,hl⟩ (by simp [hq])

theorem OMA.solution : type_of% @OMA.S_mo_115772.main := by
  intro Ω m P _ F ν T hT hn hm hf
  let (ω : Ω) : NullSingletonClass (ν ω) := hn ω
  constructor
  · intro r t
    simp only [WithTop.coe_le_coe]
    by_cases h : T ≤ t
    · have hst (ω : Ω) : stop T r (ν ω) ≤ t := by
        refine le_trans (csInf_le ?_ (mem_insert T _)) h
        exact ⟨0, by rintro x (rfl | hx); exact hT; exact hx.1⟩
      simp [hst]
    by_cases ht : 0 ≤ t
    · simp only [event_eq _ T t hT ht (lt_of_not_ge h)]
      apply measurableSet_le measurable_const
      refine Measurable.iSup fun q => ?_
      have m' := (hm (q.val : ℝ)).mono (F.mono q.property.le) le_rfl
      exact Measurable.ite (m' (measurableSet_singleton ∞)) measurable_const m'
    · have neg (ω : Ω) : ¬ stop T r (ν ω) ≤ t := by
        apply not_le.mpr
        refine lt_of_lt_of_le (lt_of_not_ge ht) (le_csInf ⟨T, Or.inl rfl⟩ ?_)
        rintro s (rfl | hs)
        · exact hT
        exact hs.1
      simp [neg]
  · filter_upwards [hf] with ω hω
    intro r t ht
    rw [event_eq _ T t hT ht.1 ht.2,
      recover _ _ (ne_top_of_le_ne_top hω (measure_mono (Iic_subset_Iic.mpr ht.2.le)))]
