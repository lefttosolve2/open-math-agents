import OMAStatements.S_mo_453128

noncomputable section

open Set Filter Topology Bornology
open scoped UniformConvergence

open OMA.S_mo_453128

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

private theorem singleton_test (φ : WeakDual 𝕜 E) :
    {φ} ∈ testSets 𝕜 E := by
  have hc : Continuous fun x : E => φ x := φ.toStrongDual.continuous
  intro ε hε
  refine ⟨{x | ‖φ x‖ < ε}, ?_, ?_⟩
  · have h := hc.norm.continuousAt (x := (0 : E))
    exact h.preimage_mem_nhds (Iio_mem_nhds (by simpa using hε))
  · intro x hx ψ hψ
    rwa [Set.mem_singleton_iff.mp hψ]

private theorem tests_nonempty : (testSets 𝕜 E).Nonempty := by
  exact ⟨{0}, singleton_test 0⟩

private theorem tests_directed : DirectedOn (· ⊆ ·) (testSets 𝕜 E) := by
  intro S hS T hT
  refine ⟨S ∪ T, ?_, subset_union_left, subset_union_right⟩
  intro ε hε
  obtain ⟨U, hU, hSU⟩ := hS ε hε
  obtain ⟨V, hV, hTV⟩ := hT ε hε
  refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
  rintro x ⟨hxU, hxV⟩ φ (hφ | hφ)
  · exact hSU x hxU φ hφ
  · exact hTV x hxV φ hφ

private instance ambientT2 : T2Space (Ambient 𝕜 E) := by
  apply UniformOnFun.t2Space_of_covering
  exact eq_univ_of_forall fun φ => mem_sUnion.mpr ⟨{φ}, singleton_test φ, by simp⟩

private theorem ambient_nhds (f : Ambient 𝕜 E) :
    (𝓝 f).HasBasis (fun p : Set (WeakDual 𝕜 E) × ℝ =>
      p.1 ∈ testSets 𝕜 E ∧ 0 < p.2)
      (fun p => {g | ∀ φ ∈ p.1, dist (values 𝕜 E g φ) (values 𝕜 E f φ) < p.2}) :=
  UniformOnFun.hasBasis_nhds_of_basis _ _ _ f tests_nonempty tests_directed
    Metric.uniformity_basis_dist

private theorem approximates_iff {A : Set (Ambient 𝕜 E)} {f : Ambient 𝕜 E} :
    Approximates 𝕜 E A f ↔ f ∈ closure A := by
  rw [mem_closure_iff_nhds_basis (ambient_nhds f)]
  constructor
  · intro h p hp
    obtain ⟨g, hg, hg'⟩ := h p.1 hp.1 p.2 hp.2
    exact ⟨g, hg, hg'⟩
  · intro h S hS ε hε
    obtain ⟨g, hg, hg'⟩ := h (S, ε) ⟨hS, hε⟩
    exact ⟨g, hg, hg'⟩

private theorem bounds_iff {A : Set (Ambient 𝕜 E)} :
    HasBounds 𝕜 E A ↔ IsVonNBounded 𝕜 A := by
  rw [(ambient_nhds (0 : Ambient 𝕜 E)).isVonNBounded_iff]
  constructor
  · intro h p hp
    obtain ⟨C, hC⟩ := h p.1 hp.1
    have hscalar : IsVonNBounded 𝕜 (Metric.closedBall (0 : 𝕜) C) :=
      (NormedSpace.isVonNBounded_iff 𝕜).mpr Metric.isBounded_closedBall
    have hball := hscalar (Metric.ball_mem_nhds (0 : 𝕜) hp.2)
    filter_upwards [hball, eventually_ne_cobounded (0 : 𝕜)] with c hc hc₀
    intro g hg
    rw [mem_smul_set_iff_inv_smul_mem₀ hc₀]
    intro φ hφ
    have hv : values 𝕜 E g φ ∈ Metric.closedBall (0 : 𝕜) C := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC g hg φ hφ
    have hsc := hc hv
    rw [mem_smul_set_iff_inv_smul_mem₀ hc₀] at hsc
    simpa [Metric.mem_ball] using hsc
  · intro h S hS
    have hs := h (S, 1) ⟨hS, zero_lt_one⟩
    obtain ⟨c, hc⟩ := hs.exists
    refine ⟨‖c‖, ?_⟩
    intro g hg φ hφ
    obtain ⟨u, hu, rfl⟩ := hc hg
    have hu' : ‖values 𝕜 E u φ‖ < 1 := by
      simpa [dist_zero_right] using hu φ hφ
    change ‖c * values 𝕜 E u φ‖ ≤ ‖c‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hu'.le

private instance ambientUniformConstSMul : UniformContinuousConstSMul 𝕜 (Ambient 𝕜 E) where
  uniformContinuous_const_smul c :=
    UniformOnFun.postcomp_uniformContinuous (uniformContinuous_const_smul c)

private theorem quasiComplete_iff_closures (M : Submodule 𝕜 (Ambient 𝕜 E)) :
    QuasiCompleteSpace 𝕜 M ↔
      ∀ A : Set (Ambient 𝕜 E), A ⊆ M → IsVonNBounded 𝕜 A → closure A ⊆ M := by
  have hi : IsUniformEmbedding (M.subtype : M → Ambient 𝕜 E) :=
    ⟨⟨rfl⟩, Subtype.val_injective⟩
  let : UniformContinuousConstSMul 𝕜 M :=
    hi.isUniformInducing.uniformContinuousConstSMul (fun _ _ => rfl)
  have hb {D : Set M} : IsVonNBounded 𝕜 D ↔ IsVonNBounded 𝕜 (M.subtype '' D) := by
    constructor
    · intro h U hU
      have hpre : M.subtype ⁻¹' U ∈ 𝓝 (0 : M) :=
        hi.isEmbedding.continuous.continuousAt.preimage_mem_nhds hU
      filter_upwards [h hpre] with c hc
      rintro f ⟨g, hg, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hc hg
      exact ⟨M.subtype z, hz, rfl⟩
    · intro h U hU
      rw [hi.isEmbedding.isInducing.nhds_eq_comap, Filter.mem_comap] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      filter_upwards [h hV, eventually_ne_cobounded (0 : 𝕜)] with c hc hc₀
      intro g hg
      rw [mem_smul_set_iff_inv_smul_mem₀ hc₀]
      apply hVU
      have hx := hc (mem_image_of_mem M.subtype hg)
      rwa [mem_smul_set_iff_inv_smul_mem₀ hc₀] at hx
  constructor
  · intro h A hAM hA
    let D : Set M := M.subtype ⁻¹' A
    have hD : M.subtype '' D = A := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hf
        exact ⟨⟨f, hAM hf⟩, hf, rfl⟩
    have hDc : IsComplete (closure D) :=
      h.quasiComplete ((hb.mpr (hD ▸ hA)).closure) isClosed_closure
    have hclosed := (hi.isComplete_iff.mpr hDc).isClosed
    have hsub : A ⊆ M.subtype '' closure D := hD ▸ image_mono subset_closure
    exact (closure_minimal hsub hclosed).trans (by
      rintro f ⟨g, _, rfl⟩
      exact g.property)
  · intro h
    constructor
    intro D hD hDc
    apply hi.isComplete_iff.mp
    apply IsClosed.isComplete
    obtain ⟨T, hT, hDT⟩ := hi.isEmbedding.isInducing.isClosed_iff.mp hDc
    have hDT' : M.subtype '' D ⊆ T := by
      rintro f ⟨g, hg, rfl⟩
      change g ∈ M.subtype ⁻¹' T
      rwa [hDT]
    have hM : closure (M.subtype '' D) ⊆ M :=
      h _ (by rintro f ⟨g, _, rfl⟩; exact g.property) (hb.mp hD)
    apply closure_subset_iff_isClosed.mp
    intro f hf
    refine ⟨⟨f, hM hf⟩, ?_, rfl⟩
    rw [← hDT]
    exact closure_minimal hDT' hT hf

private def generatedModule : Submodule 𝕜 (Ambient 𝕜 E) where
  carrier := {f | Generated 𝕜 E f}
  zero_mem' := by
    have h : evaluation 𝕜 E 0 = 0 := by
      apply (UniformOnFun.toFun (testSets 𝕜 E)).injective
      funext φ
      change φ 0 = 0
      exact map_zero φ
    rw [← h]
    exact Generated.eval 0
  add_mem' := fun hf hg => Generated.add hf hg
  smul_mem' := fun c _ hf => Generated.smul c hf

private theorem continuous_read (φ : WeakDual 𝕜 E) :
    Continuous (fun f : Ambient 𝕜 E => values 𝕜 E f φ) :=
  (UniformOnFun.uniformContinuous_eval_of_mem _ _ (by simp : φ ∈ ({φ} : Set _))
    (singleton_test φ)).continuous

private theorem closed_completion :
    IsClosed {f : Ambient 𝕜 E | InCompletion 𝕜 E f} := by
  change IsClosed
    ({f : Ambient 𝕜 E | ∀ φ ψ, values 𝕜 E f (φ + ψ) = values 𝕜 E f φ + values 𝕜 E f ψ} ∩
    ({f | ∀ (c : 𝕜) φ, values 𝕜 E f (c • φ) = c * values 𝕜 E f φ} ∩
     {f | ∀ S ∈ testSets 𝕜 E, Continuous (fun φ : S => values 𝕜 E f φ)}))
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun φ => isClosed_iInter fun ψ =>
      isClosed_eq (continuous_read (φ + ψ)) ((continuous_read φ).add (continuous_read ψ))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun φ =>
      isClosed_eq (continuous_read (c • φ)) (continuous_const.mul (continuous_read φ))
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun S => isClosed_iInter fun hS => ?_
    exact IsClosed.preimage (UniformOnFun.uniformContinuous_restrict _ _ _ hS).continuous
      (UniformFun.isClosed_setOfPred_continuous S)

private theorem generate_in_quasiComplete {M : Submodule 𝕜 (Ambient 𝕜 E)}
    (hM : QuasiCompleteSpace 𝕜 M) (he : ∀ x : E, evaluation 𝕜 E x ∈ M)
    {f : Ambient 𝕜 E} (hf : Generated 𝕜 E f) : f ∈ M := by
  induction hf with
  | eval x => exact he x
  | add _ _ hf hg => exact M.add_mem hf hg
  | smul c _ hf => exact M.smul_mem c hf
  | approx A _ hA hf ih =>
      exact (quasiComplete_iff_closures M).mp hM A ih (bounds_iff.mp hA)
        (approximates_iff.mp hf)

private theorem generate_in_completion {f : Ambient 𝕜 E} (hf : Generated 𝕜 E f) :
    InCompletion 𝕜 E f := by
  induction hf with
  | eval x =>
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => (WeakDual.eval_continuous x).comp continuous_subtype_val⟩
  | @add f g _ _ hf hg =>
      refine ⟨fun φ ψ => ?_, fun c φ => ?_, fun S hS => (hf.2.2 S hS).add (hg.2.2 S hS)⟩
      · change values 𝕜 E f (φ + ψ) + values 𝕜 E g (φ + ψ) =
          (values 𝕜 E f φ + values 𝕜 E g φ) + (values 𝕜 E f ψ + values 𝕜 E g ψ)
        simp only [hf.1, hg.1]
        abel
      · change values 𝕜 E _ (c • φ) + values 𝕜 E _ (c • φ) = _
        simp only [hf.2.1, hg.2.1]
        exact (mul_add _ _ _).symm
  | @smul c f _ hf =>
      refine ⟨fun φ ψ => ?_, fun d φ => ?_, fun S hS => continuous_const.mul (hf.2.2 S hS)⟩
      · change c * values 𝕜 E _ (φ + ψ) = _
        rw [hf.1, mul_add]
        rfl
      · change c * values 𝕜 E f (d • φ) = d * (c * values 𝕜 E f φ)
        rw [hf.2.1]
        ring
  | approx A _ _ hf ih =>
      exact closure_minimal ih closed_completion (approximates_iff.mp hf)

theorem OMA.solution : type_of% @OMA.S_mo_453128.main := by
  intro 𝕜 E _ _ _ _ _ _ f
  constructor
  · intro hf M _ hM he
    exact generate_in_quasiComplete hM he hf
  · intro h
    apply h (generatedModule (𝕜 := 𝕜) (E := E))
    · exact fun _ hg => generate_in_completion hg
    · apply (quasiComplete_iff_closures _).mpr
      intro A hA hb f hf
      exact Generated.approx A hA (bounds_iff.mpr hb) (approximates_iff.mpr hf)
    · exact Generated.eval
