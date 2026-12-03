import OMAStatements.S_mo_294682

open Bundle Set Filter Topology

namespace OMA.P_mo_294682

theorem solution : ∀ (B F : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] (S : Set (TotalSpace F E)), IsClosed S →
    IsProperMap (fun z : S => ‖z.1.2‖ ^ 2) := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS_closed
  -- Show `f : TotalSpace F E → ℝ := fun z => ‖z.2‖ ^ 2` is proper, then restrict to closed `S`.
  let f : TotalSpace F E → ℝ := fun z => ‖z.2‖ ^ 2
  have hf_cont : Continuous f := by
    have hinner : Continuous (fun z : TotalSpace F E => inner ℝ z.2 z.2) :=
      Continuous.inner_bundle (F := F) (E := E) continuous_id continuous_id
    refine hinner.congr fun z => ?_
    exact real_inner_self_eq_norm_sq z.2
  have hf_proper : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf_cont, fun K hK => ?_⟩
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let R : ℝ := max R0 0
    -- For every `x : B`, find a compact neighborhood `N x ⊆ (trivializationAt F E x).baseSet`
    -- on which the trivialization stretches norms by at most `2 * ‖G x‖`.
    have hloc : ∀ x : B, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
        IsCompact (f ⁻¹' Set.Iic R ∩ TotalSpace.proj ⁻¹' closure U) := by
      intro x
      let e := trivializationAt F E x
      have hx_base : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
      have hev := eventually_norm_symmL_trivializationAt_self_comp_lt F E x (r := 2) (by norm_num)
      have hnhds : {y : B | ‖(e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ y)‖ < 2} ∩ e.baseSet ∈ 𝓝 x :=
        Filter.inter_mem hev (e.open_baseSet.mem_nhds hx_base)
      have hreg : ∃ V : Set B, IsOpen V ∧ x ∈ V ∧ closure V ⊆
          {y : B | ‖(e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ y)‖ < 2} ∩ e.baseSet := by
        obtain ⟨V, ⟨hV_nhds, hV_closed⟩, hV_sub⟩ := (closed_nhds_basis x).mem_iff.mp hnhds
        obtain ⟨W, hWV, hW_open, hxW⟩ := mem_nhds_iff.mp hV_nhds
        exact ⟨W, hW_open, hxW, (closure_minimal hWV hV_closed).trans hV_sub⟩
      obtain ⟨V, hV_open, hxV, hV_cl⟩ := hreg
      refine ⟨V, hV_open, hxV, ?_⟩
      let G : E x →L[ℝ] F := e.continuousLinearMapAt ℝ x
      let M : ℝ := 2 * ‖G‖ * Real.sqrt R
      let C : Set (B × F) := closure V ×ˢ Metric.closedBall (0 : F) M
      have hC_comp : IsCompact C :=
        (isClosed_closure.isCompact).prod (isCompact_closedBall 0 M)
      have hC_sub_target : C ⊆ e.target := by
        rintro ⟨y, v⟩ ⟨hy, _⟩
        rw [e.target_eq]
        exact ⟨(hV_cl hy).2, trivial⟩
      have hsymm_cont : ContinuousOn e.invFun C :=
        e.continuousOn_invFun.mono hC_sub_target
      have himg_comp : IsCompact (e.invFun '' C) :=
        hC_comp.image_of_continuousOn hsymm_cont
      have hclosed : IsClosed (f ⁻¹' Set.Iic R ∩ TotalSpace.proj ⁻¹' closure V) :=
        (isClosed_Iic.preimage hf_cont).inter
          (isClosed_closure.preimage (FiberBundle.continuous_proj F E))
      refine himg_comp.of_isClosed_subset hclosed ?_
      rintro z ⟨hzf, hzp⟩
      have hzy : z.1 ∈ e.baseSet := (hV_cl hzp).2
      have hznorm : ‖z.2‖ ≤ Real.sqrt R := by
        have hsq : ‖z.2‖ ^ 2 ≤ R := hzf
        have hR0' : 0 ≤ R := le_max_right R0 0
        rw [← Real.sqrt_sq (norm_nonneg z.2)]
        exact Real.sqrt_le_sqrt hsq
      have hcoord : e.continuousLinearMapAt ℝ z.1 z.2 =
          G ((e.symmL ℝ x) (e.continuousLinearMapAt ℝ z.1 z.2)) :=
        (e.continuousLinearMapAt_symmL (R := ℝ) hx_base
          (e.continuousLinearMapAt ℝ z.1 z.2)).symm
      have hv_norm : ‖e.continuousLinearMapAt ℝ z.1 z.2‖ ≤ M := by
        rw [hcoord]
        have h1 : ‖G ((e.symmL ℝ x) (e.continuousLinearMapAt ℝ z.1 z.2))‖ ≤
            ‖G‖ * ‖((e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ z.1)) z.2‖ :=
          ContinuousLinearMap.le_opNorm G _
        have h2 : ‖((e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ z.1)) z.2‖ ≤ 2 * ‖z.2‖ := by
          have hlt := (hV_cl hzp).1
          calc ‖((e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ z.1)) z.2‖
              ≤ ‖(e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ z.1)‖ * ‖z.2‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ 2 * ‖z.2‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
        calc ‖G ((e.symmL ℝ x) (e.continuousLinearMapAt ℝ z.1 z.2))‖
            ≤ ‖G‖ * (2 * ‖z.2‖) := le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          _ = 2 * ‖G‖ * ‖z.2‖ := by ring
          _ ≤ 2 * ‖G‖ * Real.sqrt R := mul_le_mul_of_nonneg_left hznorm (by positivity)
      refine ⟨(z.1, e.continuousLinearMapAt ℝ z.1 z.2), ⟨hzp, ?_⟩, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm
      · have hz_src : z ∈ e.source := by rw [e.source_eq]; exact hzy
        have hpair : (z.1, e.continuousLinearMapAt ℝ z.1 z.2) = e z := by
          apply Prod.ext
          · exact (e.coe_fst hz_src).symm
          · rw [congrFun (e.continuousLinearMapAt_apply ℝ z.1) z.2,
              e.linearMapAt_apply z.2, if_pos hzy]
        rw [hpair]
        exact e.left_inv hz_src
    choose U hU_open hxU hU_comp using hloc
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
    have hbig_comp : IsCompact (f ⁻¹' Set.Iic R) := by
      have hunion : f ⁻¹' Set.Iic R =
          ⋃ x ∈ t, (f ⁻¹' Set.Iic R ∩ TotalSpace.proj ⁻¹' closure (U x)) := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · intro hz
          have hmem : z.1 ∈ ⋃ x ∈ t, U x := ht (Set.mem_univ z.1)
          simp only [Set.mem_iUnion] at hmem
          obtain ⟨x, hxt, hzx⟩ := hmem
          exact ⟨x, hxt, hz, subset_closure hzx⟩
        · rintro ⟨_, _, hz, _⟩; exact hz
      rw [hunion]
      exact t.isCompact_biUnion fun x _ => hU_comp x
    have hK_sub : f ⁻¹' K ⊆ f ⁻¹' Set.Iic R := by
      intro z hz
      have h1 := hR0 hz
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      exact le_trans (le_abs_self _) (le_trans h1 (le_max_left R0 0))
    exact hbig_comp.of_isClosed_subset (hK.isClosed.preimage hf_cont) hK_sub
  exact hf_proper.comp hS_closed.isProperMap_subtypeVal

end OMA.P_mo_294682

theorem OMA.solution : type_of% @OMA.S_mo_294682.main :=
  OMA.P_mo_294682.solution
