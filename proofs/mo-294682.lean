import OMAStatements.S_mo_294682

open Bundle Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  classical
  let q : TotalSpace F E → ℝ := fun z => ‖z.2‖ ^ 2
  have hq : Continuous q := by
    simpa only [q, real_inner_self_eq_norm_sq] using
      (Continuous.inner_bundle (F := F) (E := E)
        (v := fun z : TotalSpace F E => z.2) (w := fun z : TotalSpace F E => z.2)
        continuous_id continuous_id)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hq.comp continuous_subtype_val, ?_⟩
  intro K hK
  suffices h : IsCompact (q ⁻¹' K) from
    (hS.isClosedEmbedding_subtypeVal).isCompact_preimage h
  obtain ⟨M, hM⟩ := hK.bddAbove
  let r : ℝ := max 1 M
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hMr : M ≤ r ^ 2 := by
    calc
      M ≤ r := le_max_right _ _
      _ = r * 1 := (mul_one _).symm
      _ ≤ r * r := mul_le_mul_of_nonneg_left hr hr0
      _ = r ^ 2 := (pow_two _).symm
  let e := fun b : B => trivializationAt F E b
  have (b : B) : (e b).IsLinear ℝ := by
    dsimp [e]
    infer_instance
  have hlocal (b : B) : ∃ (C : ℝ) (A : Set B), 0 < C ∧ IsCompact A ∧
      b ∈ interior A ∧ ∀ a ∈ A, a ∈ (e b).baseSet ∧
        ‖(e b).continuousLinearMapAt ℝ a‖ < C := by
    obtain ⟨C, hC, hbound⟩ := eventually_norm_trivializationAt_lt F E b
    have hbase : ∀ᶠ a in 𝓝 b, a ∈ (e b).baseSet :=
      (e b).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' b)
    obtain ⟨U, hU, hUo, hbU⟩ := mem_nhds_iff.mp (hbase.and hbound)
    obtain ⟨A, hAc, hbA, hAU⟩ := exists_compact_subset hUo hbU
    exact ⟨C, A, hC, hAc, hbA, fun a ha => hU (hAU ha)⟩
  choose C A hC hAc hbA hA using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun b : B => interior (A b)) (fun _ => isOpen_interior)
    (fun b _ => mem_iUnion.mpr ⟨b, hbA b⟩)
  let P (b : B) : Set (TotalSpace F E) :=
    (fun y : B × F => TotalSpace.mk' F y.1 ((e b).symm y.1 y.2)) ''
      (A b ×ˢ Metric.closedBall (0 : F) (C b * r))
  have hPc (b : B) : IsCompact (P b) := by
    apply ((hAc b).prod (isCompact_closedBall _ _)).image_of_continuousOn
    exact (e b).continuousOn_symm.mono
      (fun _ hy => ⟨(hA b _ hy.1).1, mem_univ _⟩)
  refine (t.isCompact_biUnion (fun b _ => hPc b)).of_isClosed_subset
    (hK.isClosed.preimage hq) ?_
  intro z hz
  have hnorm : ‖z.2‖ ≤ r := le_of_sq_le_sq ((hM hz).trans hMr) hr0
  obtain ⟨b, hbt, hzb⟩ := mem_iUnion₂.mp (ht (mem_univ z.1))
  have hzA := interior_subset hzb
  obtain ⟨hzbase, hzC⟩ := hA b z.1 hzA
  let w := (e b).continuousLinearMapAt ℝ z.1 z.2
  have hw : ‖w‖ ≤ C b * r :=
    ((e b).continuousLinearMapAt ℝ z.1).le_opNorm z.2 |>.trans
      (mul_le_mul hzC.le hnorm (norm_nonneg _) (hC b).le)
  refine mem_iUnion₂.mpr ⟨b, hbt, (z.1, w), ⟨hzA, ?_⟩, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hw
  · change TotalSpace.mk' F z.1 ((e b).symm z.1 w) = z
    have hcoord : w = ((e b) z).2 :=
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ (e b) hzbase z.2
    rw [hcoord, (e b).symm_apply_apply_mk hzbase]
