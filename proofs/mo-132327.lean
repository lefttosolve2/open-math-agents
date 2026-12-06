import OMAStatements.S_mo_132327

namespace OMA.S_mo_132327

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology ContDiff Manifold

private theorem chartVolume {d : ℕ} [NeZero d] {S : Set (E (d + 1))}
    [ChartedSpace (EuclideanHalfSpace d) S]
    {l : ℕ∞ω} [IsManifold (𝓡∂ d) l S] (hl : 1 ≤ l)
    (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, E (d + 1)) l (Subtype.val : S → E (d + 1))) :
    IsLocallyFiniteMeasure (μH[d] : Measure S) ∧
      (μH[d] : Measure S) ((𝓡∂ d).boundary S) = 0 := by
  let I := 𝓡∂ d
  let μ : Measure S := μH[d]
  let ν : Measure (E d) := μH[d]
  let B := I.boundary S
  have hdim : Module.finrank ℝ (E d) = d := by simp [E]
  let : ν.IsAddHaarMeasure := by
    dsimp [ν]
    rw [← hdim]
    infer_instance
  have hplane : ν (frontier (range I)) = 0 := by
    rw [show I = 𝓡∂ d from rfl, frontier_range_modelWithCornersEuclideanHalfSpace]
    let p : E d →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hker : LinearMap.ker p.toLinearMap ≠ ⊤ := by
      intro h
      have h1 : (WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ)) : E d) ∈
          LinearMap.ker p.toLinearMap := by simp [h]
      simp [p] at h1
    have hset : {u : E d | 0 = u 0} = (LinearMap.ker p.toLinearMap : Set (E d)) := by
      ext u
      simp [p, eq_comm]
    rw [hset]
    exact Measure.addHaar_submodule ν _ hker
  have hpatch : ∀ x : S, ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ μ V < ⊤ ∧ μ (V ∩ B) = 0 := by
    intro x
    let e := extChartAt I x
    have hdiff : ContDiffWithinAt ℝ 1 (Subtype.val ∘ e.symm : E d → E (d + 1))
        (range I) (e x) := by
      have h := contMDiffAt_iff_source.mp ((hemb.of_le hl).contMDiffAt (x := x))
      exact h.contDiffWithinAt
    obtain ⟨K, t, ht, hK⟩ := hdiff.exists_lipschitzOnWith I.convex_range
    let T := t ∩ Metric.ball (e x) 1
    have hT : T ∈ 𝓝[range I] e x :=
      inter_mem ht (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one))
    obtain ⟨r, hr, hrT⟩ := Metric.mem_nhdsWithin_iff.mp hT
    let V := e.source ∩ e ⁻¹' Metric.ball (e x) r
    have ho : IsOpen V := (continuousOn_extChartAt x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) Metric.isOpen_ball
    have hx : x ∈ V := ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
    have hVT : e '' V ⊆ T := by
      rintro u ⟨y, hy, rfl⟩
      exact hrT ⟨hy.2, extChartAt_target_subset_range x (e.map_source hy.1)⟩
    have hLip : LipschitzOnWith K e.symm T := by
      intro a ha b hb
      exact hK ha.1 hb.1
    have hcompare (W : Set S) (hW : W ⊆ V) :
        μ W ≤ (K : ℝ≥0∞) ^ (d : ℝ) * ν (e '' W) := by
      have hsub := (Set.image_mono hW).trans hVT
      have hw : e.symm '' (e '' W) = W := by
        rw [image_image]
        exact (image_congr (g := id) (fun y hy => e.left_inv (hW hy).1)).trans (image_id W)
      simpa only [hw] using (hLip.mono hsub).hausdorffMeasure_image_le (Nat.cast_nonneg d)
    have hVfin : ν (e '' V) < ⊤ :=
      (measure_mono ((hVT).trans inter_subset_right)).trans_lt measure_ball_lt_top
    have hfac : (K : ℝ≥0∞) ^ (d : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg d) ENNReal.coe_ne_top
    refine ⟨V, ho, hx, (hcompare V Subset.rfl).trans_lt (ENNReal.mul_lt_top hfac hVfin), ?_⟩
    have hb : e '' (V ∩ B) ⊆ frontier (range I) := by
      rintro u ⟨y, ⟨hy, hb⟩, rfl⟩
      have hl' : l ≠ 0 := fun h => by simp [h] at hl
      have hy' : y ∈ (chartAt (EuclideanHalfSpace d) x).source := by
        rw [← extChartAt_source I x]
        exact hy.1
      have hb' := (I.isBoundaryPoint_iff_of_mem_atlas hl'
        (chart_mem_atlas (EuclideanHalfSpace d) x) hy').mp hb
      by_contra hn
      have hint := (mem_interior_iff_notMem_frontier
        (extChartAt_target_subset_range x (e.map_source hy.1))).mpr hn
      exact (mem_interior_iff_notMem_frontier (e.map_source hy.1)).mp
        ((chartAt (EuclideanHalfSpace d) x).mem_interior_extend_target
          ((chartAt (EuclideanHalfSpace d) x).map_source hy') hint) hb'
    have hzero := measure_mono_null hb hplane
    exact le_antisymm (by simpa [hzero] using hcompare (V ∩ B) inter_subset_left) bot_le
  classical
  choose V ho hx hfin hn using hpatch
  refine ⟨⟨fun x => ⟨V x, (ho x).mem_nhds (hx x), hfin x⟩⟩, ?_⟩
  obtain ⟨J, hJ, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  let : Countable J := hJ.to_subtype
  have hU : (⋃ j : J, V j) = univ := by
    rw [iUnion_subtype, hcover]
    exact eq_univ_of_forall fun x => mem_iUnion_of_mem x (hx x)
  have hBU : B = ⋃ j : J, V j ∩ B := by rw [← iUnion_inter, hU, univ_inter]
  change μ B = 0
  rw [hBU]
  exact measure_iUnion_null fun j => hn j

private theorem locallyLipschitz_test {d : ℕ} {S : Set (E (d + 1))} {U : Set S}
    {g : S → ℝ} (hg : C1Test U g) : LocallyLipschitz g := by
  intro x
  obtain ⟨F, hF, heq⟩ := hg.2.2 x
  obtain ⟨C, t, ht, hC⟩ := hF.locallyLipschitz (x : E (d + 1))
  have hv : Continuous (Subtype.val : S → E (d + 1)) := continuous_subtype_val
  refine ⟨C, (Subtype.val ⁻¹' t) ∩ {y | F y = g y},
    inter_mem (hv.continuousAt.preimage_mem_nhds ht) heq, ?_⟩
  intro a ha b hb
  have heqa : F a = g a := ha.2
  have heqb : F b = g b := hb.2
  rw [Subtype.edist_eq a b, ← heqa, ← heqb]
  exact hC ha.1 hb.1

private theorem test_h1 {d : ℕ} {S : Set (E (d + 1))} [LocallyCompactSpace S]
    {U : Set S} {μ : Measure S} [IsLocallyFiniteMeasure μ]
    {g : S → ℝ} (hg : C1Test U g) : H1 μ g := by
  classical
  have hloc := locallyLipschitz_test hg
  have hm : MemLp g 2 μ := hloc.continuous.memLp_of_hasCompactSupport hg.1
  obtain ⟨K, hK, hgK⟩ := exists_compact_superset hg.1
  obtain ⟨c, hc⟩ := (hloc.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact hK
  let b : S → ℝ≥0 := K.indicator (fun _ => c)
  have hb : LocalBound g b := by
    intro x
    by_cases hx : x ∈ tsupport g
    · have hx' : x ∈ interior K := hgK hx
      refine ⟨K, mem_of_superset (isOpen_interior.mem_nhds hx') interior_subset, ?_⟩
      simpa [b, indicator_of_mem (interior_subset hx')] using hc
    · refine ⟨(tsupport g)ᶜ, (isClosed_tsupport g).isOpen_compl.mem_nhds hx, ?_⟩
      intro a ha z hz
      simp [image_eq_zero_of_notMem_tsupport ha, image_eq_zero_of_notMem_tsupport hz]
  have hcast : (fun x => (b x : ℝ)) = K.indicator (fun _ => (c : ℝ)) := by
    ext x
    by_cases hx : x ∈ K <;> simp [b, hx]
  have hbmem : MemLp (fun x => (b x : ℝ)) 2 μ := by
    rw [hcast]
    exact memLp_indicator_const 2 hK.isClosed.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  refine ⟨hm, _, hbmem.eLpNorm_lt_top, fun ε hε => ⟨g, b, hm, hb, hbmem, le_rfl, ?_⟩⟩
  simpa using hε

private theorem exists_test_cutoff {d : ℕ} {S : Set (E (d + 1))} [LocallyCompactSpace S]
    {K V : Set S} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ F : E (d + 1) → ℝ, ContDiff ℝ 1 F ∧
      EqOn (F ∘ Subtype.val) 1 K ∧ (∀ x, F x ∈ Icc 0 1) ∧
      HasCompactSupport (F ∘ Subtype.val : S → ℝ) ∧ tsupport (F ∘ Subtype.val) ⊆ V := by
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  let A : Set (E (d + 1)) := closure (Subtype.val '' (interior L)ᶜ)
  have hdis : Disjoint A (Subtype.val '' K) := by
    rcases isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior L)) with
      ⟨O, ho, hO⟩
    apply disjoint_left.mpr
    rintro z hz ⟨x, hx, rfl⟩
    have hxO : (x : E (d + 1)) ∈ O := by
      change x ∈ Subtype.val ⁻¹' O
      rw [hO]
      exact hKL hx
    have hsub : A ⊆ Oᶜ := closure_minimal (by
      rintro _ ⟨y, hy, rfl⟩
      exact fun hyO => hy (hO ▸ hyO)) ho.isClosed_compl
    exact hsub hz hxO
  obtain ⟨F, h0, h1, hr⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ, E (d + 1)) (n := 1) isClosed_closure
    (hK.image continuous_subtype_val).isClosed hdis
  have hs : Function.support (F ∘ Subtype.val : S → ℝ) ⊆ interior L := by
    intro x hx
    by_contra h
    exact hx (h0 (subset_closure (mem_image_of_mem Subtype.val h)))
  have hts : tsupport (F ∘ Subtype.val : S → ℝ) ⊆ L :=
    closure_minimal (hs.trans interior_subset) hL.isClosed
  exact ⟨F, F.contMDiff.contDiff, (fun x hx => h1 (mem_image_of_mem Subtype.val hx)),
    hr, hL.of_isClosed_subset isClosed_closure hts, hts.trans hLV⟩

private theorem test_dense {d : ℕ} {S : Set (E (d + 1))} [LocallyCompactSpace S]
    {U : Set S} (hU : IsOpen U) {μ : Measure S} [IsLocallyFiniteMeasure μ]
    (hfull : ∀ᵐ x ∂μ, x ∈ U) {f : S → ℝ} (hf : MemLp f 2 μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g, C1Test U g ∧ eLpNorm (f - g) 2 μ < ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨g, hfg, hg⟩ := hf.induction_dense (by norm_num) (C1Test U) (μ := μ)
    (by
      intro c s hs hfin η hη
      let t := s ∩ U
      have ht : MeasurableSet t := hs.inter hU.measurableSet
      have htfin : μ t < ⊤ := (measure_mono inter_subset_left).trans_lt hfin
      have heq : t.indicator (fun _ => c) =ᵐ[μ] s.indicator (fun _ => c) := by
        filter_upwards [hfull] with x hx
        by_cases hxs : x ∈ s
        · simp [indicator_of_mem (show x ∈ t from ⟨hxs, hx⟩), hxs]
        · simp [indicator_of_notMem (show x ∉ t from fun h => hxs h.1), hxs]
      obtain ⟨θ, hθ, hhalf⟩ := exists_Lp_half ℝ μ 2 hη
      obtain ⟨ξ, hξ, hξbound⟩ := exists_eLpNorm_indicator_le (μ := μ)
        (p := 2) (by norm_num) c hθ.ne'
      have hξ' : (ξ : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hξ).ne'
      obtain ⟨K, hKt, hK, hKc, hμK⟩ :=
        ht.exists_isCompact_isClosed_sdiff_lt htfin.ne hξ'
      have hμKfin : μ K < ⊤ := (measure_mono hKt).trans_lt htfin
      obtain ⟨W, hKW, hW, _, hμW⟩ :=
        hKc.measurableSet.exists_isOpen_sdiff_lt hμKfin.ne hξ'
      let V := W ∩ U
      have hKV : K ⊆ V := subset_inter hKW (hKt.trans inter_subset_right)
      obtain ⟨F, hF, hFK, hFr, hFc, hFv⟩ := exists_test_cutoff hK (hW.inter hU) hKV
      let g : S → ℝ := fun x => F x * c
      have hgs : tsupport g ⊆ tsupport (F ∘ Subtype.val : S → ℝ) := tsupport_mul_subset_left
      have hg : C1Test U g :=
        ⟨hFc.of_isClosed_subset isClosed_closure hgs,
          hgs.trans (hFv.trans inter_subset_right),
          fun x => ⟨fun y => F y * c, hF.mul contDiff_const, EventuallyEq.rfl⟩⟩
      have hgCont : Continuous g := (hF.continuous.comp continuous_subtype_val).mul continuous_const
      have e1 : eLpNorm (g - K.indicator (fun _ => c)) 2 μ ≤ θ := by
        refine (eLpNorm_mono (g := (W \ K).indicator (fun _ => c)) fun x => ?_).trans
          (hξbound _ hμW.le)
        by_cases hx : x ∈ K
        · simp [g, hx, show F x = 1 from hFK hx]
        · by_cases hw : x ∈ W
          · simp only [Pi.sub_apply, indicator_of_notMem hx, sub_zero,
              indicator_of_mem (show x ∈ W \ K from ⟨hw, hx⟩)]
            rw [show ‖g x‖ = F x * ‖c‖ by rw [norm_mul, Real.norm_eq_abs (F x),
              abs_of_nonneg (hFr x).1]]
            exact mul_le_of_le_one_left (norm_nonneg _) (hFr x).2
          · have hh : x ∉ tsupport (F ∘ Subtype.val : S → ℝ) := fun hy => hw (hFv hy).1
            have hz := image_eq_zero_of_notMem_tsupport hh
            change F x = 0 at hz
            simp [g, hx, hw, hz]
      have e2 : eLpNorm (K.indicator (fun _ => c) - t.indicator (fun _ => c)) 2 μ ≤ θ := by
        rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hKt]
        exact hξbound _ hμK.le
      refine ⟨g, ?_, hg⟩
      rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub heq.symm)]
      simpa only [sub_add_sub_cancel] using (hhalf _ _
          (hgCont.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator hKc.measurableSet))
          ((aestronglyMeasurable_const.indicator hKc.measurableSet).sub
            (aestronglyMeasurable_const.indicator ht)) e1 e2).le)
    (by
      intro g h hg hh
      have hsub : tsupport (g + h) ⊆ tsupport g ∪ tsupport h :=
        tsupport_binop_subset (· + ·) (add_zero 0) g h
      exact ⟨(hg.1.union hh.1).of_isClosed_subset isClosed_closure hsub,
        hsub.trans (union_subset hg.2.1 hh.2.1), fun x => by
          obtain ⟨G, hG, heG⟩ := hg.2.2 x
          obtain ⟨H, hH, heH⟩ := hh.2.2 x
          exact ⟨G + H, hG.add hH, heG.add heH⟩⟩)
    (fun _ hg => (locallyLipschitz_test hg).continuous.aestronglyMeasurable) hδ.ne'
  exact ⟨g, hg, hfg.trans_lt hδε⟩

end OMA.S_mo_132327

open Set MeasureTheory
open scoped ContDiff Manifold
open OMA.S_mo_132327

theorem OMA.solution : type_of% @OMA.S_mo_132327.main := by
  intro d hd S charts l inst hl hemb himm
  dsimp only
  let : LocallyCompactSpace (EuclideanHalfSpace d) := (𝓡∂ d).locallyCompactSpace
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace d) S
  obtain ⟨hfin, hboundary⟩ := chartVolume hl hemb
  let _ := hfin
  have hl' : l ≠ 0 := fun h => by simp [h] at hl
  refine ⟨hboundary, (fun _ hg => test_h1 hg), ?_⟩
  intro f hf ε hε
  have hfull : ∀ᵐ x ∂(μH[d] : Measure S), x ∈ (𝓡∂ d).interior S := by
    rw [ae_iff]
    change (μH[d] : Measure S) ((𝓡∂ d).interior S)ᶜ = 0
    rw [(𝓡∂ d).compl_interior]
    exact hboundary
  obtain ⟨g, hg, hfg⟩ := test_dense ((𝓡∂ d).isOpen_interior hl') hfull hf hε
  exact ⟨g, hg, test_h1 hg, hfg⟩
