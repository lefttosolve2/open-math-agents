import OMAStatements.S_mo_294682

open Bundle Set Filter Topology

namespace OMA.X_mo_294682

variable {B F : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]

lemma norm_sq_proper : IsProperMap (fun z : TotalSpace F E => ‖z.2‖ ^ 2) := by
  let f : TotalSpace F E → ℝ := fun z => ‖z.2‖ ^ 2
  change IsProperMap f
  have hcontinuous : Continuous f := by
    have he : Continuous (fun z : TotalSpace F E => inner ℝ z.2 z.2) :=
      Continuous.inner_bundle (F := F) (b := fun z : TotalSpace F E => z.1) (v := fun z => z.2)
        (w := fun z => z.2) continuous_id continuous_id
    simpa [f, real_inner_self_eq_norm_sq] using he
  refine isProperMap_iff_ultrafilter_of_t2.mpr ⟨hcontinuous, ?_⟩
  intro U r hr
  let b := (U.map (π F E)).lim
  have hb : Tendsto (π F E) U (𝓝 b) := (U.map (π F E)).le_nhds_lim
  let e := trivializationAt F E b
  have hbase : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  have hchart : ∀ᶠ z : TotalSpace F E in (U : Filter (TotalSpace F E)), z.1 ∈ e.baseSet :=
    hb (e.open_baseSet.mem_nhds hbase)
  obtain ⟨C, hC, hnorm⟩ := eventually_norm_trivializationAt_lt F E b
  have hnorm' : ∀ᶠ z : TotalSpace F E in (U : Filter (TotalSpace F E)),
      ‖e.continuousLinearMapAt ℝ z.1‖ < C := hb hnorm
  have hbounded : ∀ᶠ z : TotalSpace F E in (U : Filter (TotalSpace F E)),
      ‖z.2‖ ≤ |r| + 2 := by
    have H : ∀ᶠ z in (U : Filter (TotalSpace F E)), f z < |r| + 1 :=
      hr (Iio_mem_nhds (by linarith [le_abs_self r]))
    filter_upwards [H] with z hz
    change ‖z.2‖ ^ 2 < |r| + 1 at hz
    nlinarith [sq_nonneg (‖z.2‖ - 1)]
  let y : TotalSpace F E → F := fun z => (e z).2
  let K := Metric.closedBall (0 : F) (C * (|r| + 2))
  have hk : ∀ᶠ z in (U : Filter (TotalSpace F E)), y z ∈ K := by
    filter_upwards [hbounded, hnorm', hchart] with z hz hn hzc
    change y z ∈ Metric.closedBall (0 : F) _
    rw [mem_closedBall_zero_iff]
    have bound := (e.continuousLinearMapAt ℝ z.1).le_opNorm z.2
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hzc] at bound
    exact bound.trans (mul_le_mul hn.le hz (norm_nonneg _) hC.le)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨v, _, hv⟩ := hK.ultrafilter_le_nhds' (U.map y) hk
  have hxy : Tendsto (fun z => (z.1, y z)) U (𝓝 (b, v)) :=
    hb.prodMk_nhds hv
  have hfwd : Tendsto e U (𝓝 (b, v)) := by
    apply hxy.congr'
    filter_upwards [hchart] with z hz
    exact Prod.ext (e.coe_fst' hz).symm rfl
  have htarget : (b, v) ∈ e.target := e.mk_mem_target.mpr hbase
  have hinverse : ContinuousAt e.toOpenPartialHomeomorph.symm (b, v) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
      (e.toOpenPartialHomeomorph.open_target.mem_nhds htarget)
  refine ⟨e.toOpenPartialHomeomorph.symm (b, v), ?_⟩
  change Tendsto (id : TotalSpace F E → TotalSpace F E) (U : Filter _) _
  apply (hinverse.tendsto.comp hfwd).congr'
  filter_upwards [hchart] with z hz
  exact e.symm_apply_apply (e.mem_source.mpr hz)

end OMA.X_mo_294682

theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  exact OMA.X_mo_294682.norm_sq_proper.comp hS.isProperMap_subtypeVal
