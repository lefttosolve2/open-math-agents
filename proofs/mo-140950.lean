import OMAStatements.S_mo_140950

open MeasureTheory TopologicalSpace Set in
theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  classical
  intro V _ _ T R μ hs
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  constructor
  · intro h
    have hc (v : V) : ∀ᵐ t ∂μ, R t v = 0 := h (fun _ => v) (memLp_const v)
    have hz : ∀ᵐ t ∂μ, ∀ v, R t v = 0 := by
      rcases hs with hs | hs
      · letI := hs
        filter_upwards [ae_all_iff.mpr (fun n => hc (denseSeq V n))] with t ht
        exact congrFun ((denseRange_denseSeq V).equalizer (R t).continuous continuous_const (funext ht))
      · obtain ⟨s,hsep,hs⟩ := hs.isSeparable_ae_range
        letI := hsep.separableSpace
        let X := {l : s // l.val ≠ 0}
        let U (v : V) : Set X := {l | l.val.val v ≠ 0}
        have hU (v : V) : IsOpen (U v) := by
          exact (isOpen_ne (x := (0 : ℝ))).preimage (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp continuous_subtype_val).comp continuous_subtype_val)
        have cov : univ ⊆ ⋃ v, U v := by
          intro l _
          by_contra hh
          apply l.property
          ext v
          by_contra hv
          exact hh (mem_iUnion.mpr ⟨v,hv⟩)
        obtain ⟨r,hr,hcover⟩ := isLindelof_univ.elim_countable_subcover U hU cov
        filter_upwards [hs,(ae_ball_iff hr).mpr (fun v _ => hc v)] with t ht hall
        suffices R t = 0 by simp [this]
        by_contra hn
        have hm := hcover (a := (⟨⟨R t,ht⟩,hn⟩ : X)) (mem_univ _)
        obtain ⟨v,hm⟩ := mem_iUnion.mp hm
        obtain ⟨hv,hm⟩ := mem_iUnion.mp hm
        exact hm (hall v hv)
    obtain ⟨N,hN,hM,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hz)
    exact ⟨N,hM,h0,fun t ht => by by_contra hn; exact ht (hN hn)⟩
  · rintro ⟨N,hm,h0,hN⟩ v hv
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with t ht
    exact hN t ht (v t)
