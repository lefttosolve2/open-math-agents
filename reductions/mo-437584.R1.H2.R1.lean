import OMAReductions.R_mo_437584_R1

/-!
# Finiteness of volume and a local criterion for null bisectors

The intrinsic metric gives Lipschitz inverses on small Euclidean chart balls by
bounding the lengths of images of straight segments. Compactness gives finite
Hausdorff volume. For bisectors, only the almost-everywhere smoothness of the
distance functions and the local hypersurface assertion at their smooth ties
are left as geometric hypotheses.

The chart estimate adapts the segment argument from Mathlib's
`eventually_riemannianEDist_le_edist_extChartAt`.
-/

namespace OMA.R_mo_437584_R1_H2_R1

open Bundle Manifold MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal Topology
open OMA.S_mo_437584 (Space)

section Charts

variable {m : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Space m) M]
  [IsManifold 𝓘(ℝ, Space m) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
    (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
  [IsRiemannianManifold 𝓘(ℝ, Space m) M]

private theorem chart_patch (x : M) :
    ∃ K : Set (Space m), IsCompact K ∧
      ∃ C : ℝ≥0, LipschitzOnWith C (extChartAt 𝓘(ℝ, Space m) x).symm K ∧
        (extChartAt 𝓘(ℝ, Space m) x).symm '' K ∈ 𝓝 x := by
  let I := 𝓘(ℝ, Space m)
  let e := extChartAt I x
  have hsmooth : IsContMDiffRiemannianBundle I ∞ (Space m)
      (fun y : M => TangentSpace I y) := inferInstance
  let : IsContinuousRiemannianBundle (Space m) (fun y : M => TangentSpace I y) := by
    obtain ⟨g, hg, hinner⟩ := hsmooth.exists_contMDiff
    exact ⟨g, hg.continuous, hinner⟩
  obtain ⟨C, _, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I x
  let D (y : Space m) : Space m →L[ℝ] TangentSpace I (e.symm y) :=
    mfderivWithin 𝓘(ℝ, Space m) I e.symm (range I) y
  let P : Set (Space m) := {y | ‖D y‖ₑ < C}
  have hbound : e.target ∩ P ∈ 𝓝 (e x) := by
    refine inter_mem (extChartAt_target_mem_nhds (I := I) x) ?_
    have hrange : range I = (univ : Set (Space m)) := by simp [I]
    rw [hrange, nhdsWithin_univ] at hC
    unfold P D
    rw [hrange]
    exact hC
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hbound
  let K := Metric.closedBall (e x) (r / 2)
  have hK : K ⊆ e.target ∩ P :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hnhds : e.symm '' K ∈ 𝓝 x := by
    have hp : e ⁻¹' K ∈ 𝓝 x :=
      (continuousAt_extChartAt (I := I) x).preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ (by linarith))
    refine mem_of_superset (inter_mem hp (extChartAt_source_mem_nhds (I := I) x)) ?_
    rintro y ⟨hy, hys⟩
    exact ⟨e y, hy, e.left_inv hys⟩
  refine ⟨K, isCompact_closedBall _ _, C, ?_, hnhds⟩
  intro p hp q hq
  let η := ContinuousAffineMap.lineMap (R := ℝ) p q
  let γ := e.symm ∘ η
  have hη : Icc 0 1 ⊆ η ⁻¹' (e.target ∩ P) := by
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact ((convex_closedBall _ _).segment_subset hp hq).trans hK
  simp only [preimage_inter, subset_inter_iff] at hη
  have hηsmooth : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  rw [IsRiemannianManifold.out (I := I)]
  have hlen : riemannianEDist I (e.symm p) (e.symm q) ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm (I := I) x).comp hηsmooth hη.1
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  apply hlen.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have hderiv : mfderiv[Icc 0 1] γ t =
      D (η t) ∘L mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) (⇑η) (Icc 0 1) t := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact hηsmooth.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have heval : mfderiv[Icc 0 1] γ t 1 =
      D (η t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) (⇑η) (Icc 0 1) t 1) := congr($hderiv 1)
  rw [heval]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · have htP : ‖D (η t)‖ₑ < C := hη.2 ht
    exact htP.le
  · have hline : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) (⇑η) (Icc 0 1) t =
        fderivWithin ℝ (⇑η) (Icc 0 1) t := mfderivWithin_eq_fderivWithin
    rw [hline] <;> exact le_rfl

private theorem compact_space_volume [CompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    IsFiniteMeasure (Measure.hausdorffMeasure (m : ℝ) : Measure M) := by
  classical
  let μ : Measure M := Measure.hausdorffMeasure (m : ℝ)
  choose K hK C hLip hN using fun x : M => chart_patch (m := m) x
  let V (x : M) := interior ((extChartAt 𝓘(ℝ, Space m) x).symm '' K x)
  have hV : (univ : Set M) ⊆ ⋃ x, V x := fun x _ =>
    mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hN x)⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V (fun _ => isOpen_interior) hV
  refine ⟨(measure_mono hF).trans_lt <|
    (measure_biUnion_finset_le (μ := μ) F V).trans_lt (ENNReal.sum_lt_top.mpr ?_)⟩
  intro x _
  have hvol : Measure.hausdorffMeasure (m : ℝ) (K x) < ⊤ := by
    simpa only [finrank_euclideanSpace_fin] using
      (hK x).measure_lt_top (μ := Measure.hausdorffMeasure (Module.finrank ℝ (Space m) : ℝ))
  exact (measure_mono interior_subset).trans_lt <|
    ((hLip x).hausdorffMeasure_image_le (by positivity)).trans_lt <|
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) hvol

end Charts

private theorem null_hypersurface {M : Type} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] {m : ℕ} (hm : 0 < m) {K : Set (Space (m - 1))}
    (hK : IsCompact K) {C : ℝ≥0} {f : Space (m - 1) → M} (hf : LipschitzOnWith C f K) :
    Measure.hausdorffMeasure (m : ℝ) (f '' K) = 0 := by
  have hfin : Measure.hausdorffMeasure ((m - 1 : ℕ) : ℝ) K < ⊤ := by
    simpa only [finrank_euclideanSpace_fin] using
      hK.measure_lt_top (μ := Measure.hausdorffMeasure (Module.finrank ℝ (Space (m - 1)) : ℝ))
  have hlt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast Nat.sub_lt hm Nat.one_pos
  have hzero : Measure.hausdorffMeasure (m : ℝ) K = 0 :=
    (Measure.hausdorffMeasure_zero_or_top hlt K).resolve_right hfin.ne
  exact nonpos_iff_eq_zero.mp <| (hf.hausdorffMeasure_image_le (by positivity)).trans (by simp [hzero])

/-- A distance function on a compact Riemannian manifold is smooth off a null set. -/
def H1 : Prop :=
  ∀ (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (Space m) M] [IsManifold 𝓘(ℝ, Space m) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space m) M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M], 2 ≤ m → ∀ a : M,
    ∀ᵐ x ∂(Measure.hausdorffMeasure (m : ℝ)),
      ContMDiffAt 𝓘(ℝ, Space m) 𝓘(ℝ, ℝ) 1 (fun y => dist y a) x

/-- At a tie where both distance functions are smooth, the local bisector lies
in a compact Lipschitz parametrization of codimension one. -/
def H2 : Prop :=
  ∀ (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (Space m) M] [IsManifold 𝓘(ℝ, Space m) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space m) M] [CompactSpace M] [ConnectedSpace M],
    2 ≤ m → ∀ a b x : M, a ≠ b → dist x a = dist x b →
      ContMDiffAt 𝓘(ℝ, Space m) 𝓘(ℝ, ℝ) 1 (fun y => dist y a) x →
      ContMDiffAt 𝓘(ℝ, Space m) 𝓘(ℝ, ℝ) 1 (fun y => dist y b) x →
      ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
        ∃ K : Set (Space (m - 1)), IsCompact K ∧
          ∃ (C : ℝ≥0) (f : Space (m - 1) → M), LipschitzOnWith C f K ∧
            V ∩ {y | dist y a = dist y b} ⊆ f '' K

theorem main : H1 → H2 → OMA.R_mo_437584_R1.H2 := by
  classical
  intro smooth localGraph m M _ _ _ _ _ _ _ _ _ _ hm
  refine ⟨compact_space_volume (m := m), ?_⟩
  intro a b hab
  let μ : Measure M := Measure.hausdorffMeasure (m : ℝ)
  let B : Set M := {x | dist x a = dist x b}
  let N : Set M := {x | ¬ (ContMDiffAt 𝓘(ℝ, Space m) 𝓘(ℝ, ℝ) 1 (fun y => dist y a) x ∧
    ContMDiffAt 𝓘(ℝ, Space m) 𝓘(ℝ, ℝ) 1 (fun y => dist y b) x)}
  have hN : μ N = 0 := ae_iff.mp ((smooth m M hm a).and (smooth m M hm b))
  have hpatch (x : ↥(B \ N)) :=
    let hs := not_not.mp x.property.2
    localGraph m M hm a b x hab x.property.1 hs.1 hs.2
  choose V hVo hx K hK C f hLip hSub using hpatch
  obtain ⟨T, hT, hcover⟩ := isOpen_iUnion_countable V hVo
  have hpatches : μ (⋃ x ∈ T, V x ∩ B) = 0 :=
    (measure_biUnion_null_iff hT).mpr fun x _ =>
      measure_mono_null (hSub x) (null_hypersurface (by omega) (hK x) (hLip x))
  have hB : μ B = 0 := by
    refine measure_mono_null ?_ (measure_union_null hN hpatches)
    intro y hy
    by_cases hyN : y ∈ N
    · exact Or.inl hyN
    · let x : ↥(B \ N) := ⟨y, hy, hyN⟩
      have hyV : y ∈ ⋃ x, V x := mem_iUnion.mpr ⟨x, hx x⟩
      rw [← hcover] at hyV
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hyV
      exact Or.inr (mem_iUnion₂.mpr ⟨z, hz, hyz, hy⟩)
  exact ae_iff.mpr (by simpa only [not_not] using hB)

end OMA.R_mo_437584_R1_H2_R1
