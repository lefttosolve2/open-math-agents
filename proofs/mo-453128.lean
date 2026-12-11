import OMAStatements.S_mo_453128

/- Crux: ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] (A : Set (OMA.S_mo_453128.Ambient 𝕜 E)),
  OMA.S_mo_453128.HasBounds 𝕜 E A ↔ Bornology.IsVonNBounded 𝕜 A. -/

noncomputable section

open Set Filter Topology
open scoped Pointwise UniformConvergence
open OMA.S_mo_453128

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

private theorem testSets_empty : (∅ : Set (WeakDual 𝕜 E)) ∈ testSets 𝕜 E := by
  intro ε hε
  exact ⟨univ, univ_mem, by simp⟩

private theorem testSets_directed : DirectedOn (· ⊆ ·) (testSets 𝕜 E) := by
  intro S hS T hT
  refine ⟨S ∪ T, ?_, subset_union_left, subset_union_right⟩
  intro ε hε
  obtain ⟨U, hU, hUS⟩ := hS ε hε
  obtain ⟨V, hV, hVT⟩ := hT ε hε
  exact ⟨U ∩ V, inter_mem hU hV, fun x hx φ hφ =>
    hφ.elim (hUS x hx.1 φ) (hVT x hx.2 φ)⟩

private theorem ambient_basis (f : Ambient 𝕜 E) :
    (𝓝 f).HasBasis
      (fun i : Set (WeakDual 𝕜 E) × ℝ => i.1 ∈ testSets 𝕜 E ∧ 0 < i.2)
      (fun i => {g | ∀ φ ∈ i.1, dist (values 𝕜 E g φ) (values 𝕜 E f φ) < i.2}) :=
  UniformOnFun.hasBasis_nhds_of_basis _ _ _ f ⟨∅, testSets_empty⟩
    testSets_directed Metric.uniformity_basis_dist

private theorem bounds_iff_bounded (A : Set (Ambient 𝕜 E)) :
    HasBounds 𝕜 E A ↔ Bornology.IsVonNBounded 𝕜 A := by
  rw [(ambient_basis (0 : Ambient 𝕜 E)).isVonNBounded_iff]
  constructor
  · intro h i hi
    obtain ⟨C, hC⟩ := h i.1 hi.1
    have hε := hi.2
    refine Absorbs.of_norm ⟨max C 0 / i.2 + 1, fun c hc g hg => ?_⟩
    have hcpos : 0 < ‖c‖ := by
      have := div_nonneg (le_max_right C 0) hε.le
      linarith
    have hcne : c ≠ 0 := norm_pos_iff.mp hcpos
    refine Set.mem_smul_set.mpr ⟨c⁻¹ • g, ?_, smul_inv_smul₀ hcne g⟩
    intro φ hφ
    change dist (c⁻¹ * values 𝕜 E g φ) 0 < i.2
    rw [dist_zero_right, norm_mul, norm_inv, ← div_eq_inv_mul, div_lt_iff₀ hcpos]
    calc
      ‖values 𝕜 E g φ‖ ≤ C := hC g hg φ hφ
      _ ≤ max C 0 := le_max_left _ _
      _ < i.2 * ‖c‖ := by
        have h := (div_lt_iff₀ hε).mp (show max C 0 / i.2 < ‖c‖ by linarith)
        simpa only [mul_comm] using h
  · intro h S hS
    obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (h (S, 1) ⟨hS, zero_lt_one⟩)
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 r
    refine ⟨‖c‖, fun g hg φ hφ => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp (hr c hc.le hg)
    have hvφ : ‖values 𝕜 E v φ‖ < 1 := by
      have hdist : dist (values 𝕜 E v φ) 0 < 1 := hv φ hφ
      rwa [dist_zero_right] at hdist
    change ‖c * values 𝕜 E v φ‖ ≤ ‖c‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hvφ.le

private theorem approximates_iff_mem_closure (A : Set (Ambient 𝕜 E)) (f : Ambient 𝕜 E) :
    Approximates 𝕜 E A f ↔ f ∈ closure A := by
  rw [mem_closure_iff_nhds_basis (ambient_basis f)]
  exact ⟨fun h i hi => h i.1 hi.1 i.2 hi.2, fun h S hS ε hε => h (S, ε) ⟨hS, hε⟩⟩

private theorem testSets_singleton (φ : WeakDual 𝕜 E) : {φ} ∈ testSets 𝕜 E := by
  intro ε hε
  have hcont : Continuous φ := map_continuous φ
  have hU := hcont.continuousAt (x := (0 : E)) (Metric.ball_mem_nhds (φ 0) hε)
  refine ⟨φ ⁻¹' Metric.ball (φ 0) ε, hU, ?_⟩
  intro x hx ψ hψ
  simpa only [Set.mem_singleton_iff.mp hψ, Set.mem_preimage, Metric.mem_ball,
    map_zero, dist_zero_right] using hx

private theorem testSets_cover : ⋃₀ (testSets 𝕜 E) = univ :=
  eq_univ_of_forall fun φ => mem_sUnion_of_mem (mem_singleton φ) (testSets_singleton φ)

private theorem continuous_values (φ : WeakDual 𝕜 E) :
    Continuous (fun f : Ambient 𝕜 E => values 𝕜 E f φ) :=
  (UniformOnFun.uniformContinuous_eval testSets_cover φ).continuous

private theorem completion_closed : IsClosed {f : Ambient 𝕜 E | InCompletion 𝕜 E f} := by
  have hadd : ∀ φ ψ : WeakDual 𝕜 E,
      IsClosed {f : Ambient 𝕜 E |
        values 𝕜 E f (φ + ψ) = values 𝕜 E f φ + values 𝕜 E f ψ} :=
    fun φ ψ => isClosed_eq (continuous_values (φ + ψ))
      ((continuous_values φ).add (continuous_values ψ))
  have hsmul : ∀ (c : 𝕜) (φ : WeakDual 𝕜 E),
      IsClosed {f : Ambient 𝕜 E | values 𝕜 E f (c • φ) = c * values 𝕜 E f φ} :=
    fun c φ => isClosed_eq (continuous_values (c • φ))
      (continuous_const.mul (continuous_values φ))
  have hrest : ∀ S ∈ testSets 𝕜 E,
      IsClosed {f : Ambient 𝕜 E | Continuous (fun φ : S => values 𝕜 E f φ)} := by
    intro S hS
    exact (UniformFun.isClosed_setOfPred_continuous S (β := 𝕜)).preimage
      (UniformOnFun.uniformContinuous_restrict _ _ _ hS).continuous
  unfold InCompletion
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun φ => isClosed_iInter (hadd φ)).inter
    ((isClosed_iInter fun c => isClosed_iInter (hsmul c)).inter
      (isClosed_iInter fun S => isClosed_iInter (hrest S)))

private theorem generated_inCompletion {f : Ambient 𝕜 E} (hf : Generated 𝕜 E f) :
    InCompletion 𝕜 E f := by
  induction hf with
  | eval x =>
      exact ⟨fun φ ψ => rfl, fun c φ => rfl,
        fun S _ => (WeakDual.eval_continuous x).comp continuous_subtype_val⟩
  | @add f g _ _ hf hg =>
      refine ⟨fun φ ψ => ?_, fun c φ => ?_, fun S hS => (hf.2.2 S hS).add (hg.2.2 S hS)⟩
      · change values 𝕜 E f (φ + ψ) + values 𝕜 E g (φ + ψ) = _
        rw [hf.1, hg.1]
        exact add_add_add_comm _ _ _ _
      · change values 𝕜 E f (c • φ) + values 𝕜 E g (c • φ) = _
        rw [hf.2.1, hg.2.1]
        exact (mul_add _ _ _).symm
  | @smul c f _ hf =>
      refine ⟨fun φ ψ => ?_, fun a φ => ?_, fun S hS => continuous_const.mul (hf.2.2 S hS)⟩
      · change c * values 𝕜 E f (φ + ψ) = _
        rw [hf.1]
        exact mul_add _ _ _
      · change c * values 𝕜 E f (a • φ) = _
        rw [hf.2.1]
        exact mul_left_comm _ _ _
  | approx A _ _ ha ih =>
      exact (closure_minimal ih completion_closed) ((approximates_iff_mem_closure A _).mp ha)

private theorem bounded_subtype_iff (M : Submodule 𝕜 (Ambient 𝕜 E)) (A : Set M) :
    Bornology.IsVonNBounded 𝕜 A ↔
      Bornology.IsVonNBounded 𝕜 (Subtype.val '' A : Set (Ambient 𝕜 E)) := by
  rw [Bornology.isVonNBounded_iff_tendsto_smallSets_nhds (S := A),
    Bornology.isVonNBounded_iff_tendsto_smallSets_nhds (S := Subtype.val '' A)]
  rw [show 𝓝 (0 : M) = comap Subtype.val (𝓝 (0 : Ambient 𝕜 E)) from nhds_subtype_eq_comap,
    smallSets_comap_eq_comap_image, tendsto_comap_iff]
  have hm (c : 𝕜) : (Subtype.val '' (c • A) : Set (Ambient 𝕜 E)) = c • (Subtype.val '' A) := by
    change Subtype.val '' ((c • ·) '' A) = (c • ·) '' (Subtype.val '' A)
    rw [image_image, image_image]
    rfl
  simp only [Function.comp_def, hm]

private def generatedSubmodule (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Submodule 𝕜 (Ambient 𝕜 E) where
  carrier := {f | Generated 𝕜 E f}
  zero_mem' := by
    have hzero : evaluation 𝕜 E (0 : E) = 0 := by
      apply (UniformOnFun.toFun (testSets 𝕜 E)).injective
      funext φ
      exact map_zero φ
    rw [← hzero]
    exact Generated.eval 0
  add_mem' := Generated.add
  smul_mem' := Generated.smul

private theorem generated_quasiComplete : QuasiCompleteSpace 𝕜 (generatedSubmodule 𝕜 E) := by
  constructor
  intro A hA hclosed
  let B : Set (Ambient 𝕜 E) := Subtype.val '' A
  have hB : HasBounds 𝕜 E B :=
    (bounds_iff_bounded B).mpr ((bounded_subtype_iff _ A).mp hA)
  apply (isComplete_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp
  change IsComplete B
  apply IsClosed.isComplete
  apply isClosed_of_closure_subset
  intro g hg
  have hgen : ∀ x ∈ B, Generated 𝕜 E x := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hg' : Generated 𝕜 E g :=
    Generated.approx B hgen hB ((approximates_iff_mem_closure B g).mpr hg)
  let x : generatedSubmodule 𝕜 E := ⟨g, hg'⟩
  have hx : x ∈ closure A := closure_subtype.mpr hg
  exact ⟨x, hclosed.closure_eq ▸ hx, rfl⟩

private theorem mem_of_bounded_closure (M : Submodule 𝕜 (Ambient 𝕜 E))
    (hM : QuasiCompleteSpace 𝕜 M) {A : Set (Ambient 𝕜 E)} (hAM : A ⊆ (M : Set _))
    (hA : HasBounds 𝕜 E A) {f : Ambient 𝕜 E} (hf : f ∈ closure A) : f ∈ M := by
  letI : T2Space (Ambient 𝕜 E) := UniformOnFun.t2Space_of_covering testSets_cover
  letI : ContinuousConstSMul 𝕜 M :=
    (Topology.IsInducing.subtypeVal (t := (M : Set (Ambient 𝕜 E)))).continuousConstSMul id rfl
  let B : Set M := Subtype.val ⁻¹' A
  have hBA : Subtype.val '' B = A := by
    change Subtype.val '' (Subtype.val ⁻¹' A : Set M) = A
    rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact inter_eq_left.mpr hAM
  have hb : Bornology.IsVonNBounded 𝕜 B :=
    (bounded_subtype_iff M B).mpr (hBA.symm ▸ (bounds_iff_bounded A).mp hA)
  have hcomplete : IsComplete (closure B) := hM.quasiComplete hb.closure isClosed_closure
  have hclosed : IsClosed (Subtype.val '' closure B : Set (Ambient 𝕜 E)) :=
    ((isComplete_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mpr hcomplete).isClosed
  have hsub : A ⊆ (Subtype.val '' closure B : Set (Ambient 𝕜 E)) := by
    rw [← hBA]
    exact image_mono subset_closure
  obtain ⟨g, _, rfl⟩ := closure_minimal hsub hclosed hf
  exact g.property

theorem OMA.solution : type_of% @OMA.S_mo_453128.main := by
  intro 𝕜 E _ _ _ _ _ _ f
  constructor
  · intro hf M _ hM heval
    induction hf with
    | eval x => exact heval x
    | add _ _ hf hg => exact M.add_mem hf hg
    | smul c _ hf => exact M.smul_mem c hf
    | approx A _ hA ha ih =>
        exact mem_of_bounded_closure M hM ih hA ((approximates_iff_mem_closure A _).mp ha)
  · intro h
    exact h (generatedSubmodule 𝕜 E) (fun _ hg => generated_inCompletion hg)
      generated_quasiComplete (fun x => Generated.eval x)
